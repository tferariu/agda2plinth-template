\begin{code}[hide]

open import Lib
open import Haskell.Prelude hiding (lookup) renaming (True to true; False to false)
open import Relation.Binary.PropositionalEquality.Core
open import Value2

module Value3  where

-- Defining an abstract Value, does not get exported since Value exists in Plinth
-- We cannot use the same definitions as Plinth because they are optimized for
-- Blockchain use and not amenable to proofs.
-- https://plutus.cardano.intersectmbo.org/haddock/latest/plutus-ledger-api/src/PlutusLedgerApi.V1.Value.html#Value

postulate
  V : ValAxioms
open ValAxioms V

subValue : Value -> Value -> Value
subValue a b = addValue a (negValue b)

instance
  iEqValue : Eq Value
  iEqValue ._==_ = eqValue

  iOrdFromLessThanValue : OrdFromLessThan Value
  iOrdFromLessThanValue .OrdFromLessThan._<_ = lt

  iOrdVal : Ord Value
  iOrdVal = record
    { OrdFromLessThan iOrdFromLessThanValue }

  iNumberValue : Number Value
  iNumberValue = record { Constraint = λ x → ⊤ ; fromNat = λ n → fNat n }

  iNumValue : Num Value
  iNumValue .MinusOK _ _         = ⊤
  iNumValue .NegateOK _          = ⊤
  iNumValue .Num.FromIntegerOK _ = ⊤
  iNumValue ._+_ x y             = addValue x y 
  iNumValue ._-_ x y             = subValue x y 
  iNumValue ._*_ x y             = x 
  iNumValue .negate x            = negValue x 
  iNumValue .abs x               = x 
  iNumValue .signum x            = x 
  iNumValue .fromInteger i       = assetClassValue ada i

\end{code}

\newcommand\vEqV{%
\begin{code}
v=v : ∀ (a : Value) -> (a == a) ≡ true
v=v a = ≡vto== a a refl
\end{code}
}

\newcommand\vSSone{%
\begin{code}
switchSides : ∀ (a b c : Value) -> a - b ≡ c -> a ≡ c + b
switchSides a b c p rewrite sym p
  | assocVal a (negValue b) b | commVal (negValue b) b
  | v-v b | addValIdR a = refl
\end{code}
}

\newcommand\vSStwo{%
\begin{code}
switchSides' : ∀ (a b c : Value) -> a + b ≡ c -> a ≡ c - b
switchSides' a b c p rewrite sym p
  | assocVal a b (negValue b) | v-v b | addValIdR a = refl
\end{code}
}
