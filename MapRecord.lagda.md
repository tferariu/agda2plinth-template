```
module MapRecord where

import Relation.Binary.PropositionalEquality
open Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Axiom.Extensionality.Propositional using (Extensionality)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
```

The interface is a record indexed by the key type `K`, rather than
a module parameterised by its operations. Keys must have decidable
equality: without it, no implementation could satisfy both
`lookup-extend` and `lookup-extend-≢`.

```
record MapAxioms (K : Set) : Set₁ where
  field
    _≟_    : DecidableEquality K
    Map    : Set → Set
    empty  : ∀{V : Set} → Map V
    lookup : ∀{V : Set} → Map V → K → Maybe V
    extend : ∀{V : Set} → Map V → K → V → Map V
    lookup-empty :
      ∀{V : Set} {k : K} → lookup {V} empty k ≡ nothing
    lookup-extend :
      ∀{V : Set} {m : Map V} {k : K} {v : V}
        → lookup (extend m k v) k ≡ just v
    lookup-extend-≢ :
      ∀{V : Set} {m : Map V} {k k′ : K} {v : V}
        → k ≢ k′ → lookup (extend m k v) k′ ≡ lookup m k′
    map-ext :
      ∀{V : Set} {m m′ : Map V}
        → (∀ (k : K) → lookup m k ≡ lookup m′ k) → m ≡ m′
```

The axiom `map-ext` says that maps are extensional: two maps that
agree on every lookup are equal.

A generic development: anything proved here holds for every
implementation. Extending a map at two distinct keys gives the
same result in either order.

```
module Theory {K : Set} (M : MapAxioms K) where
  open MapAxioms M
  open Relation.Binary.PropositionalEquality.≡-Reasoning

  extend-comm : ∀{V : Set} {m : Map V} {k k′ : K} {v v′ : V}
    → k ≢ k′
    → extend (extend m k v) k′ v′ ≡ extend (extend m k′ v′) k v
  extend-comm {V} {m} {k} {k′} {v} {v′} k≢k′ = map-ext pointwise
    where
    pointwise : ∀ (j : K)
      → lookup (extend (extend m k v) k′ v′) j
        ≡ lookup (extend (extend m k′ v′) k v) j
    pointwise j with k ≟ j | k′ ≟ j
    ... | yes refl | yes refl = ⊥-elim (k≢k′ refl)
    ... | yes refl | no k′≢j =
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
      ∎
```

One implementation: maps as functions from keys to `Maybe` values.
Since `Map V` is a function type, `map-ext` is function
extensionality, which Agda does not provide. So `FunMap` takes it as
a hypothesis.

```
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
  ... | no _     = refl
```
