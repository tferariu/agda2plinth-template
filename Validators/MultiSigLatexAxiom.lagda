\begin{code}[hide]
open import Haskell.Prelude 
open import Lib
open import Value4

module Validators.MultiSigLatexAxiom where

-- Defining the types of our Plinth Datum, referred to as Label in Agda

\end{code}

\newcommand\msLabel{%
\begin{code}
data Label : Set where
  Holding : Label
  Collecting : Value -> PubKeyHash -> Integer -> List PubKeyHash -> Label
\end{code}
}

\begin{code}[hide]

{-# COMPILE AGDA2HS Label #-}

\end{code}

\newcommand\msDatum{%
\begin{code}
Datum = (AssetClass × Label)
\end{code}
}

\begin{code}[hide]



{-# COMPILE AGDA2HS Datum #-}

-- The abstract ScriptContext
record ScriptContext : Set where
    field     
        inputVal      : Value
        outputVal     : Value
        outputDatum   : Datum
        payments      : List (PubKeyHash × Value)
        signature     : PubKeyHash
        continues     : Bool
        inputRef      : TxOutRef
        mint          : Integer
        tokCurrSymbol : CurrencySymbol
        validInterval : POSIXTimeRange

-- Functions equivalent to Plinth ScriptContext functions or provided by our template
--https://plutus.cardano.intersectmbo.org/haddock/latest/plutus-ledger-api/PlutusLedgerApi-V3-Data-Contexts.html#t:ScriptContext

newDatum : ScriptContext -> Datum
newDatum ctx = ScriptContext.outputDatum ctx

oldValue : ScriptContext -> Value
oldValue ctx = ScriptContext.inputVal ctx

newValue : ScriptContext -> Value
newValue ctx = ScriptContext.outputVal ctx

continuing : ScriptContext -> Bool
continuing ctx = ScriptContext.continues ctx

getPayment' : PubKeyHash -> Value -> List (PubKeyHash × Value) -> Value
getPayment' pkh v [] = emptyValue
getPayment' pkh v ((pkh' , v') ∷ xs) = if pkh == pkh' && v == v' then v else getPayment' pkh v xs

getPayment : PubKeyHash -> Value -> ScriptContext -> Value
getPayment pkh v ctx = getPayment' pkh v (ScriptContext.payments ctx)

getMintedAmount : ScriptContext -> Integer
getMintedAmount ctx = ScriptContext.mint ctx 

ownCurrencySymbol : ScriptContext -> CurrencySymbol
ownCurrencySymbol = ScriptContext.tokCurrSymbol

ownAssetClass : TokenName -> ScriptContext -> AssetClass
ownAssetClass tn ctx = (ownCurrencySymbol ctx , tn)

checkTokenIn : AssetClass -> ScriptContext -> Bool
checkTokenIn ac ctx = assetClassValueOf (ScriptContext.inputVal ctx) ac == 1


checkTokenOut : AssetClass -> ScriptContext -> Bool
checkTokenOut ac ctx = assetClassValueOf (ScriptContext.outputVal ctx) ac == 1
        
checkSigned : PubKeyHash -> ScriptContext -> Bool
checkSigned sig ctx = sig == ScriptContext.signature ctx

checkTokenBurned : AssetClass -> ScriptContext -> Bool
checkTokenBurned tok ctx = ScriptContext.mint ctx == -1

consumes : TxOutRef -> ScriptContext -> Bool
consumes oref ctx = oref == ScriptContext.inputRef ctx

continuingAddr : Address -> ScriptContext -> Bool
continuingAddr addr ctx = ScriptContext.continues ctx

newDatumAddr : Address -> ScriptContext -> Datum
newDatumAddr adr ctx = newDatum ctx

newValueAddr : Address -> ScriptContext -> Value
newValueAddr adr ctx = newValue ctx

checkTokenOutAddr : Address -> AssetClass -> ScriptContext -> Bool
checkTokenOutAddr adr = checkTokenOut

checkPayment : PubKeyHash -> Value -> ScriptContext -> Bool
checkPayment pkh v ctx = getPayment pkh v ctx == v


validRange : ScriptContext -> POSIXTimeRange
validRange ctx = ScriptContext.validInterval ctx

-- The type of the Plinth Redeemer, referred to as Input in Agda
\end{code}

\newcommand\msRedeemer{%
\begin{code}
data Redeemer : Set where
  Propose : Value -> PubKeyHash -> Integer -> Redeemer
  Add     : PubKeyHash -> Redeemer
  Pay     : Redeemer
  Cancel  : Redeemer
  Stop    : Redeemer
\end{code}
}

\begin{code}[hide]

{-# COMPILE AGDA2HS Redeemer #-}

-- The type of the smart contract parameters
\end{code}

\newcommand\msParams{%
\begin{code}
record Params : Set where
    no-eta-equality
    pattern
    field
        authSigs  : List PubKeyHash
        minSigs : Nat
        maxWait : Integer
open Params public
\end{code}
}

\begin{code}[hide]

{-# COMPILE AGDA2HS Params #-}

-- Helper functions of the validator




\end{code}


\newcommand\msInsert{%
\begin{code}
insert : PubKeyHash -> List PubKeyHash -> List PubKeyHash
insert pkh [] = (pkh ∷ [])
insert pkh (x ∷ l') = if (pkh == x)
  then (x ∷ l')
  else (x ∷ (insert pkh l'))
\end{code}
}

  
\newcommand\msExpired{%
\begin{code}
expired : Integer -> ScriptContext -> Bool
expired d ctx = before (record { getPOSIXTime = d }) (validRange ctx) 
\end{code}
}

\newcommand\msNotTooLate{%
\begin{code}
notTooLate : Params -> Integer -> ScriptContext -> Bool
notTooLate par d ctx =
  before (record { getPOSIXTime = d - (maxWait par) }) (validRange ctx)
\end{code}
}


\begin{code}[hide]

{-# COMPILE AGDA2HS insert #-}
{-# COMPILE AGDA2HS expired #-}
{-# COMPILE AGDA2HS notTooLate #-}

-- The Validator
\end{code}

\newcommand\msProposeI{%
\begin{code}
agdaValidator : Params -> Datum -> Redeemer -> ScriptContext -> Bool
agdaValidator par (tok , lab) red ctx = checkTokenIn tok ctx &&
  (case (lab , red) of λ where
    (Holding , (Propose v pkh d)) ->
      newValue ctx == oldValue ctx && geq (oldValue ctx) (v + minValue) &&
      geq v minValue && notTooLate par d ctx && continuing ctx &&
      checkTokenOut tok ctx && (case (newDatum ctx) of λ where
        (tok' , Holding) -> False
        (tok' , (Collecting v' pkh' d' sigs')) ->
          v == v' && pkh == pkh' && d == d' && sigs' == [] && tok == tok' )
\end{code}
}

\newcommand\msAddI{%
\begin{code}
    ((Collecting v pkh d sigs) , (Add sig)) ->
      newValue ctx == oldValue ctx && checkSigned sig ctx &&
      elem sig (authSigs par) && continuing ctx &&
      checkTokenOut tok ctx && (case (newDatum ctx) of λ where
        (tok' , Holding) -> False
        (tok' , (Collecting v' pkh' d' sigs')) ->
          v == v' && pkh == pkh' && d == d' &&
          sigs' == insert sig sigs && tok == tok' )
\end{code}
}

\newcommand\msCancelI{%
\begin{code}
    ((Collecting v pkh d sigs) , Cancel) ->
      newValue ctx == oldValue ctx && continuing ctx &&
      (checkTokenOut tok ctx) && (case (newDatum ctx) of λ where
        (tok' , Holding) -> expired d ctx && tok == tok'
        (tok' , (Collecting v' pkh' d' sigs')) -> False)
\end{code}
}

\newcommand\msPayI{%
\begin{code}
    ((Collecting v pkh d sigs) , Pay) ->
      (lengthNat sigs) >= (minSigs par) && continuing ctx &&
      (checkTokenOut tok ctx) && (case (newDatum ctx) of λ where
        (tok' , Holding) -> checkPayment pkh v ctx &&
          ((newValue ctx) + v) == oldValue ctx && tok == tok'
        (tok' , (Collecting v' pkh' d' sigs')) -> False)
\end{code}
}

\newcommand\msStopI{%
\begin{code}
    (Holding , Stop) -> lovelaces x2MinValue > lovelaces (oldValue ctx) &&
      not (continuing ctx) && checkTokenBurned tok ctx
\end{code}
}

\newcommand\msOtherI{%
\begin{code}
    _ -> False )
\end{code}
}

\begin{code}[hide]



{-# COMPILE AGDA2HS agdaValidator #-}

-- Helper functions of the Minting Policy Script

\end{code}

\newcommand\msCheckDatum{%
\begin{code}
checkDatum : Address -> TokenName -> ScriptContext -> Bool
checkDatum addr tn ctx = case (newDatumAddr addr ctx) of λ where
  (tok , Holding) -> ownAssetClass tn ctx == tok
  (tok , (Collecting _ _ _ _)) -> False
\end{code}
}

\newcommand\msCheckValue{%
\begin{code}
checkValue : Address -> TokenName -> ScriptContext -> Bool
checkValue addr tn ctx = geq (newValueAddr addr ctx) x2MinValue &&
  checkTokenOutAddr addr (ownAssetClass tn ctx) ctx
\end{code}
}

\newcommand\msNoDups{%
\begin{code}
noDups : List PubKeyHash -> Bool
noDups [] = True
noDups (x ∷ xs) = not (elem x xs) && noDups xs
\end{code}
}

\newcommand\msCheckParams{%
\begin{code}
checkParams : Params -> Bool
checkParams par  = (noDups (par .authSigs)) &&
  (lengthNat (par .authSigs) >= par .minSigs) && par .maxWait > 0 
\end{code}
}

\newcommand\msPolicy{%
\begin{code}
agdaPolicy : Params -> Address -> TxOutRef -> TokenName ->
  ⊤ -> ScriptContext -> Bool
agdaPolicy par addr oref tn _ ctx =
  if      amt == 1  then continuingAddr addr ctx &&
                         consumes oref ctx &&
                         checkDatum addr tn ctx &&
                         checkValue addr tn ctx &&
                         checkParams par
  else if amt == -1 then not (continuingAddr addr ctx)
       else False
  where
    amt = getMintedAmount ctx
\end{code}
}



\begin{code}[hide]




{-# COMPILE AGDA2HS noDups #-}
{-# COMPILE AGDA2HS checkParams #-}
{-# COMPILE AGDA2HS checkDatum #-}
{-# COMPILE AGDA2HS checkValue #-}

-- The Thread Token Minting Policy


{-# COMPILE AGDA2HS agdaPolicy #-}


\end{code}
