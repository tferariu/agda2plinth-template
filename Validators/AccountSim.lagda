\begin{code}[hide]

open import Haskell.Prelude hiding (lookup)
open import Lib
open import Value

module Validators.AccountSim where


-- Defining the types of our Plinth Datum, referred to as Label in Agda

Label = List (PubKeyHash × Value)
Datum = (AssetClass × Label)

{-# COMPILE AGDA2HS Label #-}
{-# COMPILE AGDA2HS Datum #-}

record ScriptContext : Set where
    field     
        inputVal         : Value
--The value of the smart contract going into the transaction        
        outputVal        : Value
--The value of the smart contract coming out of the transaction
        outputDatum      : Datum
--The datum of the smart contract coming out of the transaction        
        payments         : List (PubKeyHash × Value)
--A list of any relevant value payments and who they are addressed to        
        signature        : PubKeyHash
--The signatory for the current transaction        
        continues        : Bool
--A boolean representing whether the smart contract has self-perpetuated       
        inputRef         : TxOutRef
--The reference of an input consumed in this transaction        
        mint             : Integer
--How many tokens are being minted        
        tokCurrSymbol    : CurrencySymbol
--The currency symbol of the token being minted        
        validInterval    : POSIXTimeRange
--The validity interval for this transaction


newDatum : ScriptContext -> Datum
newDatum ctx = ScriptContext.outputDatum ctx

oldValue : ScriptContext -> Value
oldValue ctx = ScriptContext.inputVal ctx

newValue : ScriptContext -> Value
newValue ctx = ScriptContext.outputVal ctx

continuing : ScriptContext -> Bool
continuing ctx = ScriptContext.continues ctx

checkTokenOut : AssetClass -> ScriptContext -> Bool
checkTokenOut ac ctx
  = assetClassValueOf (ScriptContext.outputVal ctx) ac == 1

checkTokenOutAddr : Address -> AssetClass -> ScriptContext -> Bool
checkTokenOutAddr adr = checkTokenOut

getMintedAmount : ScriptContext -> Integer
getMintedAmount ctx = ScriptContext.mint ctx 

getPayment' : PubKeyHash -> List (PubKeyHash × Value) -> Value
getPayment' pkh [] = emptyValue
getPayment' pkh ((pkh' , v) ∷ xs)
  = if pkh == pkh' then v else getPayment' pkh xs

getPayment : PubKeyHash -> ScriptContext -> Value
getPayment pkh ctx = getPayment' pkh (ScriptContext.payments ctx)

ownCurrencySymbol : ScriptContext -> CurrencySymbol
ownCurrencySymbol = ScriptContext.tokCurrSymbol

ownAssetClass : TokenName -> ScriptContext -> AssetClass
ownAssetClass tn ctx = (ownCurrencySymbol ctx , tn)

checkTokenIn : AssetClass -> ScriptContext -> Bool
checkTokenIn ac ctx = assetClassValueOf (ScriptContext.inputVal ctx) ac == 1
     
checkSigned : PubKeyHash -> ScriptContext -> Bool
checkSigned sig ctx = ScriptContext.signature ctx == sig

checkTokenBurned : AssetClass -> ScriptContext -> Bool
checkTokenBurned tok ctx = ScriptContext.mint ctx == -1

consumes : TxOutRef -> ScriptContext -> Bool
consumes oref ctx = ScriptContext.inputRef ctx == oref

continuingAddr : Address -> ScriptContext -> Bool
continuingAddr addr ctx = ScriptContext.continues ctx

newDatumAddr : Address -> ScriptContext -> Datum
newDatumAddr adr ctx = newDatum ctx

newValueAddr : Address -> ScriptContext -> Value
newValueAddr adr ctx = newValue ctx



checkPayment : PubKeyHash -> Value -> ScriptContext -> Bool
checkPayment pkh v ctx = getPayment pkh ctx == v

validRange : ScriptContext -> POSIXTimeRange
validRange ctx = ScriptContext.validInterval ctx

-- The type of the Plinth Redeemer, referred to as Input in Agda

data Redeemer : Set where
  Open      : PubKeyHash -> Redeemer
  Close     : PubKeyHash -> Redeemer
  Deposit   : PubKeyHash -> Value -> Redeemer
  Withdraw  : PubKeyHash -> Value -> Redeemer
  Transfer  : PubKeyHash -> PubKeyHash -> Value -> Redeemer
  Stop      : Redeemer

insert : PubKeyHash -> Value -> Label -> Label
insert pkh val [] = ((pkh , val) ∷ [])
insert pkh val ((x , y) ∷ xs) = if (pkh == x)
  then ((pkh , val) ∷ xs)
  else ((x , y) ∷ (insert pkh val xs))

delete : PubKeyHash -> Label -> Label
delete pkh [] = []
delete pkh ((x , y) ∷ xs) = if (pkh == x)
  then xs
  else ((x , y) ∷ (delete pkh xs))

lookup : PubKeyHash -> Label -> Maybe Value
lookup pkh [] = Nothing
lookup pkh ((x , y) ∷ xs) = if (pkh == x)
  then Just y
  else lookup pkh xs

Params = ⊤

{-# COMPILE AGDA2HS insert #-}
{-# COMPILE AGDA2HS delete #-}
{-# COMPILE AGDA2HS lookup #-}
{-# COMPILE AGDA2HS Redeemer #-}
{-# COMPILE AGDA2HS Params #-}

isJust : Maybe Value -> Bool
isJust Nothing = False
isJust (Just v) = True

isNothing : Maybe Value -> Bool
isNothing Nothing = True
isNothing (Just v) = False

checkEmpty : Maybe Value -> Bool
checkEmpty Nothing = False
checkEmpty (Just v) = v == emptyValue

checkWithdraw : AssetClass -> Maybe Value -> PubKeyHash -> Value
                -> Label -> ScriptContext -> Bool
checkWithdraw tok Nothing _ _ _ _ = False
checkWithdraw tok (Just v) pkh val map ctx =
  geq val emptyValue && geq v val &&
  newDatum ctx == (tok , insert pkh (v - val) map)

checkDeposit : AssetClass -> Maybe Value -> PubKeyHash -> Value
               -> Label -> ScriptContext -> Bool
checkDeposit tok Nothing _ _ _ _ = False
checkDeposit tok (Just v) pkh val map ctx =
  geq val emptyValue &&
  newDatum ctx == (tok , insert pkh (v + val) map)

checkTransfer : AssetClass -> Maybe Value -> Maybe Value -> PubKeyHash
              -> PubKeyHash -> Value -> Label -> ScriptContext -> Bool
checkTransfer tok Nothing _ _ _ _ _ _ = False
checkTransfer tok (Just vF) Nothing _ _ _ _ _ = False
checkTransfer tok (Just vF) (Just vT) from to val map ctx =
  geq val emptyValue && geq vF val && from /= to &&
  newDatum ctx == (tok , insert from (vF - val) (insert to (vT + val) map))

{-# COMPILE AGDA2HS checkEmpty #-}
{-# COMPILE AGDA2HS checkWithdraw #-}
{-# COMPILE AGDA2HS checkDeposit #-}
{-# COMPILE AGDA2HS checkTransfer #-}

agdaValidator : Params -> Datum -> Redeemer -> ScriptContext -> Bool
agdaValidator par (tok , map) red ctx = checkTokenIn tok ctx &&
  (case red of λ where
    (Open pkh) -> checkTokenOut tok ctx && continuing ctx &&
                  checkSigned pkh ctx && isNothing (lookup pkh map) &&
                  newDatum ctx == (tok , insert pkh emptyValue map) &&
                  newValue ctx == oldValue ctx
    (Close pkh) -> checkTokenOut tok ctx && continuing ctx &&
                   checkSigned pkh ctx && checkEmpty (lookup pkh map) &&
                   newDatum ctx == (tok , delete pkh map) &&
                   newValue ctx == oldValue ctx
    (Deposit pkh val) -> checkTokenOut tok ctx && continuing ctx &&
                         checkSigned pkh ctx &&
                         checkDeposit tok (lookup pkh map) pkh val map ctx &&
                         newValue ctx == oldValue ctx + val
    (Withdraw pkh val) -> checkTokenOut tok ctx && continuing ctx &&
                          checkSigned pkh ctx &&
                          checkWithdraw tok (lookup pkh map) pkh val map ctx &&
                          newValue ctx == oldValue ctx - val
    (Transfer from to val) ->
      checkTokenOut tok ctx && continuing ctx && checkSigned from ctx &&
      checkTransfer tok (lookup from map) (lookup to map) from to val map ctx &&
      newValue ctx == oldValue ctx 
    Stop -> checkTokenBurned tok ctx && not (continuing ctx) && map == [] )

checkDatum : Address -> TokenName -> ScriptContext -> Bool
checkDatum addr tn ctx = case (newDatumAddr addr ctx) of λ where
  (tok , map) -> ownAssetClass tn ctx == tok && map == []

checkValue : Address -> TokenName -> ScriptContext -> Bool
checkValue addr tn ctx
  = checkTokenOutAddr addr (ownAssetClass tn ctx) ctx &&
    newValueAddr addr ctx == minValue +
    assetClassValue (ownAssetClass tn ctx) 1

agdaPolicy : Params -> Address -> TxOutRef -> TokenName
  -> ⊤ -> ScriptContext -> Bool
agdaPolicy par addr oref tn _ ctx =
  if      amt == 1  then continuingAddr addr ctx && consumes oref ctx &&
                         checkDatum addr tn ctx && checkValue addr tn ctx
  else if amt == -1 then not (continuingAddr addr ctx)
       else False
  where
    amt = getMintedAmount ctx

{-# COMPILE AGDA2HS agdaValidator #-}
{-# COMPILE AGDA2HS checkDatum #-}
{-# COMPILE AGDA2HS checkValue #-}
{-# COMPILE AGDA2HS agdaPolicy #-}


\end{code}


