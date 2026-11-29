```
module Value2 where

import Relation.Binary.PropositionalEquality
open Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Axiom.Extensionality.Propositional using (Extensionality)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
--open import Data.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Bool
open import Lib hiding (Map)
open import Haskell.Prelude hiding (lookup; _==_) renaming (True to true; False to false)
```

The interface is a record indexed by the key type `K`, rather than
a module parameterised by its operations. Keys must have decidable
equality: without it, no implementation could satisfy both
`lookup-extend` and `lookup-extend-≢`.

```
record MapAxioms (K : Set) (V : Set) : Set₁ where
  field
    _≟_    : DecidableEquality K
    Map    : Set -> Set -> Set
    empty  : Map K V
    lookup : K -> Map K V -> Maybe V
    insert : K -> V -> Map K V -> Map K V
    lookup-empty : {k : K} -> lookup k empty ≡ Nothing
    lookup-insert : {k : K} {v : V} {m : Map K V}
      -> lookup k (insert k v m) ≡ Just v
    lookup-insert-≢ : {k k' : K} {v : V} {m : Map K V}
      -> k ≢ k' -> lookup k' (insert k v m) ≡ lookup k' m
    map-ext : {m m' : Map K V}
      -> (∀ (k : K) -> lookup k m ≡ lookup k m') -> m ≡ m'


record ValAxioms : Set₁ where
  field
    Value : Set
    eqValue : Value -> Value -> Bool
    lt : Value -> Value -> Bool
    gt : Value -> Value -> Bool
    leq : Value -> Value -> Bool
    geq : Value -> Value -> Bool
    emptyValue : Value
    minValue : Value
    x2MinValue : Value
    negValue : Value -> Value
    addValue : Value -> Value -> Value
    commVal : ∀ (a b : Value) -> addValue a b ≡ addValue b a
    assocVal : ∀ (a b c : Value)
      -> addValue (addValue a b) c ≡ addValue a (addValue b c)
    ==vto≡ : ∀ (a b : Value) -> (eqValue a b) ≡ true -> a ≡ b
    ≡vto== : ∀ (a b : Value) -> a ≡ b -> (eqValue a b) ≡ true
    sumLemma : ∀ (a b : Value)
           -> geq a emptyValue ≡ true
           -> geq b emptyValue ≡ true
           -> geq (addValue a b) emptyValue ≡ true
    diffLemma : ∀ (a b : Value)
            -> geq a b ≡ true
            -> geq (addValue a (negValue b)) emptyValue ≡ true
    addValIdL : ∀ (a : Value) -> addValue emptyValue a ≡ a
    addValIdR : ∀ (a : Value) -> addValue a emptyValue ≡ a
    v-v : ∀ (a : Value) -> addValue a (negValue a) ≡ emptyValue
    geqRefl : ∀ (a : Value) -> geq a a ≡ true
    doubleNeg : ∀ (a : Value) -> a ≡ negValue (negValue a)
    notGeqToLt : ∀ (a b : Value) -> geq a b ≡ false -> lt a b ≡ true
    ltToGt : ∀ (a b : Value) -> lt a b ≡ true -> gt b a ≡ true
    geqTrans : ∀ (a b c : Value) ->
             geq a b ≡ true -> geq b c ≡ true -> geq a c ≡ true
    geqAddTrans : ∀ (a b c d : Value)
              -> geq a (addValue b c) ≡ true
              -> geq b d ≡ true
              -> geq a (addValue d c) ≡ true
    geqSub : ∀ (a b c : Value)
         -> geq a (addValue b c) ≡ true
         -> geq (addValue a (negValue b)) c ≡ true
                          
    lovelaces : Value -> Integer
    lovelaceLemma : ∀ (a : Value) 
                -> (lovelaces a >= lovelaces x2MinValue) ≡ true
                -> geq a x2MinValue ≡ true
    assetClassValueOf : Value -> AssetClass -> Integer

    assetClassValue : AssetClass -> Integer -> Value
    fNat : Nat -> Value

module Test {K : Set} (V : ValAxioms) where
  postulate
    A : ValAxioms
  open ValAxioms V
  v=v : ∀ (a : Value) -> (eqValue a a) ≡ true
  v=v = λ a → ≡vto== a a refl
```

The axiom `map-ext` says that maps are extensional: two maps that
agree on every lookup are equal.

A generic development: anything proved here holds for every
implementation. Extending a map at two distinct keys gives the
same result in either order.

```

module Theory {K V : Set} (M : MapAxioms K V) where
  open MapAxioms M
  open Relation.Binary.PropositionalEquality.≡-Reasoning

{-  extend-comm : ∀ {m : Map K V} {k k' : K} {v v' : V}
    → k ≢ k'
    → insert k v (insert k' v' m) ≡ insert k' v' (insert k v m)
  extend-comm {m} {k} {k'} {v} {v'} k≢k' = map-ext pointwise
    where
    pointwise : ∀ (kk : K) -> lookup kk (insert k v (insert k' v' m)) ≡
      lookup kk (insert  k' v' (insert k v m))
    pointwise kk with k ≟ kk | k' ≟ kk
    ... | yes refl | yes refl = ⊥-elim (k≢k' refl)
    ... | yes refl | no p = {!!}
    ... | no p | yes refl = {!!}
    ... | no p | no p' rewrite
      lookup-insert-≢ {v = v} {m = (insert k' v' m)} p
      | (lookup-insert-≢ {v = v'} {m = (insert k v m)} p) = {!!} !!! -}
    --with k ≟ kk | k' ≟ kk
    --... a | b = ?
--map-ext pointwise
--    where
--    pointwise : ∀ (j : K)
--      → lookup (extend (extend m k v) k′ v′) j
--        ≡ lookup (extend (extend m k′ v′) k v) j
--    pointwise j with k ≟ j | k′ ≟ j
--    ... | yes refl | yes refl = ⊥-elim (k≢k′ refl)
--    ... | yes refl | no k′≢j =

{-
      begin
        lookup (extend (extend m k v) k′ v′) k
      ≡⟨ lookup-extend-≢ k′≢j ⟩
        lookup (extend m k v) k
      ≡⟨ lookup-extend ⟩
        just v
      ≡⟨ lookup-extend ⟨
        lookup (extend (extend m k′ v′) k v) k
      ∎
    ... | no k≢j | yes refl =
      begin
        lookup (extend (extend m k v) k′ v′) k′
      ≡⟨ lookup-extend ⟩
        just v′
      ≡⟨ lookup-extend ⟨
        lookup (extend m k′ v′) k′
      ≡⟨ lookup-extend-≢ k≢j ⟨
        lookup (extend (extend m k′ v′) k v) k′
      ∎
    ... | no k≢j | no k′≢j =
      begin
        lookup (extend (extend m k v) k′ v′) j
      ≡⟨ lookup-extend-≢ k′≢j ⟩
        lookup (extend m k v) j
      ≡⟨ lookup-extend-≢ k≢j ⟩
        lookup m j
      ≡⟨ lookup-extend-≢ k′≢j ⟨
        lookup (extend m k′ v′) j
      ≡⟨ lookup-extend-≢ k≢j ⟨
        lookup (extend (extend m k′ v′) k v) j
      ∎ -}
```

One implementation: maps as functions from keys to `Maybe` values.
Since `Map V` is a function type, `map-ext` is function
extensionality, which Agda does not provide. So `FunMap` takes it as
a hypothesis.

```
{-
FunMap : ∀{K : Set} → DecidableEquality K → Extensionality 0ℓ 0ℓ
  → MapAxioms K
FunMap {K} _≟_ funext = record
  { _≟_    = _≟_
  ; Map    = λ V → K → Maybe V
  ; empty  = λ _ → nothing
  ; lookup = λ m k → m k
  ; extend = λ m k v k′ → ext m k v k′ (k ≟ k′)
  ; lookup-empty    = refl
  ; lookup-extend   = λ {V} {m} {k} {v} → lemma₁ m k v
  ; lookup-extend-≢ = λ {V} {m} {k} {k′} {v} k≢k′ → lemma₂ m k k′ v k≢k′
  ; map-ext         = funext
  }
  where
  ext : ∀{V : Set} → (K → Maybe V) → (k : K) → V → (k′ : K)
    → Dec (k ≡ k′) → Maybe V
  ext m k v k′ (yes _) = just v
  ext m k v k′ (no _)  = m k′

  lemma₁ : ∀{V : Set} (m : K → Maybe V) (k : K) (v : V)
    → ext m k v k (k ≟ k) ≡ just v
  lemma₁ m k v with k ≟ k
  ... | yes _  = refl
  ... | no k≢k = ⊥-elim (k≢k refl)

  lemma₂ : ∀{V : Set} (m : K → Maybe V) (k k′ : K) (v : V)
    → k ≢ k′ → ext m k v k′ (k ≟ k′) ≡ m k′
  lemma₂ m k k′ v k≢k′ with k ≟ k′
  ... | yes k≡k′ = ⊥-elim (k≢k′ k≡k′)
  ... | no _     = refl-}
```
