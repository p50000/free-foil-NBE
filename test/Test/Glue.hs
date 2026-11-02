{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleInstances     #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
-- | Definitions with glue, on the composed language: the folded readback
-- keeps the defined names, the unfolded readback gives the normal form, and
-- conversion compares defined names folded first, without unfolding them.
-- The tests follow those of #29. A context that never speculates decides
-- conversion as the definitions do.
module Test.Glue (tests) where

import           System.Timeout           (timeout)
import           Test.Tasty
import           Test.Tasty.HUnit
import           Test.Tasty.QuickCheck

import           Control.Monad.Free.Foil  (alphaEquiv)
import           Control.Monad.Foil       (Sinkable (..))
import qualified FreeFoil.NbE             as NbE
import           FreeFoil.NbE             (HasDefinitions (..))
import           FreeFoil.NbE.Conversion  (convertible)
import           FreeFoil.NbE.Definitions (Defined, Unfolding (..), withUnfolding)

import           Fragments.Combined       (Pat, Sig)

import           Test.Definitions         (withDefined)
import           Test.Fragments           (budgeted, natural, parseIn, resolve, withFree)
import           Test.Monolith            (genTerm)

tests :: TestTree
tests = testGroup "glue (composed language)"
  [ testGroup "folded readback"
      [ folded "keeps a defined name" arith "four" "four"
      , folded "under a constructor" arith "suc four" "suc four"
      , folded "keeps an application of a definition" arith plusTwoTwo plusTwoTwo
      , folded "through a projection" arith "fst (four, zero)" "four"
      , folded "under a binder" arith "\\y. plus y two" "\\y. plus y two"
      , folded "keeps an eliminator on a defined name" arith recTwo recTwo
      , folded "keeps a projection of a defined pair" pairs "fst p" "fst p"
      , folded "keeps a name defined as another" nested "four'" "four'"
      , foldedWhnf "keeps an application of a definition at the head" arith plusTwoTwo plusTwoTwo
      ]
  , testGroup "unfolded readback"
      [ unfolded "a defined name" arith "four" (natural 4)
      , unfolded "an eliminator on a defined name" arith recTwo (natural 2)
      , unfolded "under a binder" arith
          "\\y. plus y two"
          ("\\y. natrec y { zero -> " ++ natural 2 ++ " ; suc (k, r) -> suc r }")
      , unfolded "a projection of a defined pair" pairs "fst p" (natural 2)
      , unfolded "a name defined as another" nested "four'" (natural 4)
      , unfoldedWhnf "an application of a definition at the head" arith plusTwoTwo (natural 4)
      , unfoldedWhnf "a defined name under a binder, frozen" arith "\\y. plus y two" "\\y. plus y two"
      , testProperty "of the folded readback is the unfolded readback" propFoldedThenUnfolded
      ]
  , testGroup "conversion under definitions"
      [ convertibleCase "a name and its unfolding" arith "four" plusTwoTwo True
      , convertibleCase "a name and its normal form" arith "four" (natural 4) True
      , convertibleCase "two different names" arith "four" "two" False
      , convertibleCase "one name on different arguments with equal unfoldings" constant "k zero two" "k zero four" True
      , convertibleCase "one name on different arguments with different unfoldings" constant "k two zero" "k four zero" False
      , convertibleCase "a defined function and its η-expansion" arith "plus" "\\m. \\n. plus m n" True
      , convertibleCase "a defined function and its η-expansion under a constant function" constant "k plus zero" "k (\\m. \\n. plus m n) zero" True
      , testCase "compares folded sides without unfolding" $
          withFree $ \scope0 env0 ->
            withDefined scope0 env0 omega $ \ctx scope env -> do
              let t = parseIn scope env "a omega"
              result <- timeout 1000000 (pure $! convertible scope ctx t t)
              result @?= Just True
      , testProperty "agrees with a context that never speculates" propNoSpeculation
      ]
  ]

-- | The definitions with the default strategy of conversion: every glued
-- value is unfolded, and no folded sides are compared.
newtype NoSpeculation n = NoSpeculation (Defined Pat Sig n)

instance Sinkable NoSpeculation where
  sinkabilityProof rename (NoSpeculation defined) = NoSpeculation (sinkabilityProof rename defined)

instance HasDefinitions NoSpeculation Pat Sig where
  contextDefinition scope (NoSpeculation defined) = contextDefinition scope defined
  contextUnfolding scope (NoSpeculation defined) = contextUnfolding scope defined

-- | On random pairs of mixed terms over the definitions, and on a term and
-- itself, conversion with smalltt's strategy agrees with conversion that
-- unfolds every definition. A case is discarded when a check does not
-- finish.
propNoSpeculation :: Property
propNoSpeculation =
  forAll (sized (genTerm names)) $ \rawT ->
  forAll (oneof [pure rawT, sized (genTerm names)]) $ \rawU ->
    withFree $ \scope0 env0 ->
      withDefined scope0 env0 constant $ \ctx scope env ->
        let t = resolve scope env rawT
            u = resolve scope env rawU
        in ioProperty $ budgeted (convertible scope ctx t u, convertible scope (NoSpeculation ctx) t u) $
             \(speculating, unfolding) -> speculating == unfolding
  where
    names = map fst constant ++ ["a", "b"]

-- * Programs

arith :: [(String, String)]
arith =
  [ ("two", natural 2)
  , ("plus", "\\m. \\n. natrec m { zero -> n ; suc (k, r) -> suc r }")
  , ("four", plusTwoTwo)
  ]

plusTwoTwo :: String
plusTwoTwo = "plus two two"

recTwo :: String
recTwo = "natrec two { zero -> zero ; suc (k, r) -> suc r }"

-- | A constant function over the arithmetic definitions, whose
-- applications agree folded only on equal arguments.
constant :: [(String, String)]
constant = arith ++ [("k", "\\x. \\y. x")]

-- | A definition whose body has no normal form.
omega :: [(String, String)]
omega = [("omega", "(\\w. w w) (\\w. w w)")]

-- | A defined pair over the arithmetic definitions.
pairs :: [(String, String)]
pairs = arith ++ [("p", "(two, zero)")]

-- | A name defined as another defined name.
nested :: [(String, String)]
nested = arith ++ [("four'", "four")]

readsBackAs :: Unfolding -> String -> [(String, String)] -> String -> String -> TestTree
readsBackAs unfolding name definitions t expected = testCase name $
  withFree $ \scope0 env0 ->
    withDefined scope0 env0 definitions $ \ctx scope env ->
      let result = NbE.nf scope (withUnfolding unfolding ctx) (parseIn scope env t)
      in assertBool (show result) (alphaEquiv scope result (parseIn scope env expected))

folded, unfolded :: String -> [(String, String)] -> String -> String -> TestTree
folded = readsBackAs Folded
unfolded = readsBackAs Unfolded

-- | The weak-head normal form, read back on a side, is the expected term.
whnfReadsBackAs :: Unfolding -> String -> [(String, String)] -> String -> String -> TestTree
whnfReadsBackAs unfolding name definitions t expected = testCase name $
  withFree $ \scope0 env0 ->
    withDefined scope0 env0 definitions $ \ctx scope env ->
      let result = NbE.whnf scope (withUnfolding unfolding ctx) (parseIn scope env t)
      in assertBool (show result) (alphaEquiv scope result (parseIn scope env expected))

foldedWhnf, unfoldedWhnf :: String -> [(String, String)] -> String -> String -> TestTree
foldedWhnf = whnfReadsBackAs Folded
unfoldedWhnf = whnfReadsBackAs Unfolded

convertibleCase :: String -> [(String, String)] -> String -> String -> Bool -> TestTree
convertibleCase name definitions t u expected = testCase name $
  withFree $ \scope0 env0 ->
    withDefined scope0 env0 definitions $ \ctx scope env ->
      convertible scope ctx (parseIn scope env t) (parseIn scope env u) @?= expected

-- | On random mixed terms over the arithmetic definitions and the free
-- variables, normalising the folded normal form unfolds it to the normal
-- form. Terms contain functions, so a case is discarded when a normal form
-- does not finish.
propFoldedThenUnfolded :: Property
propFoldedThenUnfolded =
  forAll (sized (genTerm (map fst arith ++ ["a", "b"]))) $ \raw ->
    withFree $ \scope0 env0 ->
      withDefined scope0 env0 arith $ \ctx scope env ->
        let t = resolve scope env raw
            normal = NbE.nf scope ctx t
            foldedForm = NbE.nf scope (withUnfolding Folded ctx) t
        in ioProperty $ budgeted (normal, foldedForm) $ \(normal', folded') ->
             alphaEquiv scope (NbE.nf scope ctx folded') normal'
