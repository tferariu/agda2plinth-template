\begin{code}[hide]

open import Lib
open import Haskell.Prelude hiding (lookup) renaming (True to true; False to false)
open import Relation.Binary.PropositionalEquality.Core

module Value4 where

-- Defining an abstract Value, does not get exported since Value exists in Plinth
-- We cannot use the same definitions as Plinth because they are optimized for
-- Blockchain use and not amenable to proofs.
-- https://plutus.cardano.intersectmbo.org/haddock/latest/plutus-ledger-api/src/PlutusLedgerApi.V1.Value.html#Value

\end{code}


\newcommand\vDef{%
\begin{code}
postulate
  Value : Set
\end{code}
}

\newcommand\vOps{%
\begin{code}
postulate
  eqValue : Value -> Value -> Bool 
  addValue : Value -> Value -> Value
  negValue : Value -> Value

subValue : Value -> Value -> Value
subValue v1 v2 = addValue v1 (negValue v2)
\end{code}
}




\newcommand\vComp{%
\begin{code}
postulate
  geq : Value -> Value -> Bool

leq : Value -> Value -> Bool
leq l r = geq r l

gt : Value -> Value -> Bool
gt l r = geq l r && not (eqValue l r)

lt : Value -> Value -> Bool
lt l r = leq l r && not (eqValue l r)
\end{code}
}



                                         
\newcommand\vHelper{%
\begin{code}
postulate
  assetClassValueOf : Value -> AssetClass -> Integer
  assetClassValue : AssetClass -> Integer -> Value

lovelaces : Value -> Integer
lovelaces v = assetClassValueOf v ada

lovelaceValue : Integer -> Value
lovelaceValue a = assetClassValue ada a
\end{code}
}

\newcommand\vInstance{%
\begin{code}
instance
  iEqValue : Eq Value
  iEqValue ._==_ = eqValue

  iOrdFromLessThanValue : OrdFromLessThan Value
  iOrdFromLessThanValue .OrdFromLessThan._<_ = lt

  iOrdVal : Ord Value
  iOrdVal = record
    { OrdFromLessThan iOrdFromLessThanValue }

  iNumberValue : Number Value
  iNumberValue = record { Constraint = λ x → ⊤
    ; fromNat = λ n → assetClassValue ada (Integer.pos n) }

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
  iNumValue .fromInteger n       = assetClassValue ada n
\end{code}
}

\newcommand\vBuiltin{%
\begin{code}
emptyValue : Value
emptyValue = lovelaceValue 0

minValue : Value
minValue = lovelaceValue 3000000
  
x2MinValue : Value
x2MinValue = minValue + minValue
\end{code}
}


\newcommand\vOpsP{%
\begin{code}
postulate
  commVal : ∀ (a b : Value) -> a + b ≡ b + a
  assocVal : ∀ (a b c : Value) -> (a + b) + c ≡ a + (b + c)  
  eqSym : ∀ (a b : Value) -> (a == b) ≡ (b == a)
  doubleNeg : ∀ (a : Value) -> a ≡ negValue (negValue a)
  addValIdL : ∀ (a : Value) -> emptyValue + a ≡ a
  addValIdR : ∀ (a : Value) -> a + emptyValue ≡ a
\end{code}
}

\newcommand\vPostulate{%
\begin{code}
postulate 
  ==vto≡ : ∀ (a b : Value) -> (a == b) ≡ true -> a ≡ b
  ≡vto== : ∀ (a b : Value) -> a ≡ b -> (a == b) ≡ true
\end{code}
}


\newcommand\vDN{%
\begin{code}
postulate
  v-v : ∀ (a : Value) -> a - a ≡ emptyValue
\end{code}
}


\newcommand\vGEQRefl{%
\begin{code}
postulate
  geqRefl : ∀ (a : Value) -> geq a a ≡ true
\end{code}
}


\newcommand\vGEQprop{%
\begin{code}
postulate
  geqMono : ∀ {a b c d : Value}
    -> geq a b ≡ true -> geq c d ≡ true
    -> geq (a + c) (b + d) ≡ true
  geqMonoR : ∀ {a b : Value} (c : Value)
    -> geq a b ≡ true -> geq (a + c) (b + c) ≡ true
  geqMonoL : ∀ {a b : Value} (c : Value)
    -> geq a b ≡ true -> geq (c + a) (c + b) ≡ true
    
  geqTrans : ∀ (a b c : Value) -> geq a b ≡ true
    -> geq b c ≡ true -> geq a c ≡ true
  notGeqToLt : ∀ (a b : Value) -> geq a b ≡ false -> lt a b ≡ true
\end{code}
}

\begin{code}[hide]
  geqMin : geq minValue emptyValue ≡ true
  
  lovelaceLemma : ∀ (a : Value) 
                -> (lovelaces a >= lovelaces x2MinValue) ≡ true
                -> geq a x2MinValue ≡ true
  lovelaceLT : (lovelaces minValue < lovelaces x2MinValue) ≡ true


ltToGt : ∀ (a b : Value) -> lt a b ≡ true -> gt b a ≡ true
ltToGt a b p rewrite (eqSym a b) = p

auxGAT : ∀ (a b c d : Value)
  -> geq (a + b - b) (b + c + d - b) ≡ true -> geq a (d + c) ≡ true
auxGAT a b c d p rewrite assocVal a b (negValue b)
  | commVal b c | assocVal c b d | assocVal c (b + d) (negValue b)
  | commVal b d | assocVal d b (negValue b) | v-v b | addValIdR a
  | addValIdR d | commVal c d = p

geqAddTrans : ∀ (a b c d : Value)
            -> geq a (b + c) ≡ true
            -> geq b d ≡ true
            -> geq a (d + c) ≡ true
geqAddTrans a b c d p1 p2
  = auxGAT a b c d (geqMonoR (negValue b) (geqMono p1 p2))

auxGS : ∀ (a b c : Value) -> geq (a - b) (b + c - b) ≡ true -> geq (a - b) c ≡ true
auxGS a b c p rewrite commVal b c | assocVal c b (negValue b)
  | v-v b | addValIdR c = p

geqSub : ∀ (a b c : Value)
       -> geq a (b + c) ≡ true
       -> geq (a - b) c ≡ true
geqSub a b c p = auxGS a b c (geqMonoR (negValue b) p)
\end{code}


\newcommand\vEqV{%
\begin{code}
v=v : ∀ (a : Value) -> (a == a) ≡ true
v=v a = ≡vto== a a refl
\end{code}
}


\newcommand\vSumLem{%
\begin{code}
sumLemma : ∀ (a b : Value)
         -> geq a emptyValue ≡ true
         -> geq b emptyValue ≡ true
         -> geq (a + b) emptyValue ≡ true
\end{code}
}

\newcommand\vDiffLem{%
\begin{code}
diffLemma : ∀ (a b : Value)
  -> geq a b ≡ true
  -> geq (a - b) emptyValue ≡ true
\end{code}
}

\begin{code}[hide]
auxSL : ∀ (a b : Value)
  -> geq (a + b) (emptyValue + emptyValue) ≡ true
  -> geq (a + b) emptyValue ≡ true
auxSL a b p rewrite addValIdL emptyValue = p

sumLemma a b p1 p2 = auxSL a b (geqMono p1 p2)

diffLemma a b p rewrite sym (v-v b)
  = geqMonoR (negValue b) p
\end{code}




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

