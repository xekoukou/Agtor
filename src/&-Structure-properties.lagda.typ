#import "common.typ": *

#show: init-color-my-agda


= *&*-Structure Properties

/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
open import MLTT.List
open import UF.Subsingletons

open import PredP
open Pred
open Pred₂
open ΣPred
open import Lists
```
*/
#box-code()[
```agda
module &-Structure-properties (Msg : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
]

/*
```agda
open import Msg-Pred Msg Secret
open import Msg-Pred-properties Msg Secret
open import &-Structure Msg Secret
```
*/

#box-code()[
```agda
_is-Reacting : EType 𝓥 → 𝓤₀ ̇
(_ , is-reacting) is-Reacting = 𝟙
(_ , is-emitting) is-Reacting = 𝟘

_is-Emitting : EType 𝓥 → 𝓤₀ ̇
(_ , is-reacting) is-Emitting = 𝟘
(_ , is-emitting) is-Emitting = 𝟙

Reactor : ∀ 𝓥 → _
Reactor 𝓥 = Σ et ꞉ EType 𝓥 , (et is-Reacting)

Emitter : ∀ 𝓥 → _
Emitter 𝓥 = Σ et ꞉ EType 𝓥 , (et is-Emitting)

_＝ₑₗ_ : ∀ {𝓥} → (x y : EType 𝓥) → 𝓤 ⊔ 𝓥 ̇
x ＝ₑₗ y = (x str ＝ y str) × (< < y > > ⇔ₚ < < x > >)

module &-Struct₂ {𝓥} {𝓦} = ΣPred₂ {C = &-has-prop 𝓥 𝓦} (λ s e → cons-is-non-empty) (λ s e → cons-is-non-empty)

open &-Struct₂ public

emitter-in : &-Struct 𝓥 𝓦 → 𝓤 ⊔ (𝓥 ⁺) ⊔ 𝓦 ̇
emitter-in p = Σ v ꞉ _ , < p > (v , is-emitting)

reactor-in : &-Struct 𝓥 𝓦 → 𝓤 ⊔ (𝓥 ⁺) ⊔ 𝓦 ̇
reactor-in p = Σ v ꞉ _ , < p > (v , is-reacting)


⋁r∈_ : &-Struct 𝓥 𝓦 → MType (𝓤 ⊔ 𝓥 ⁺ ⊔ 𝓦)
⋁r∈_ &p =
    (λ x → Σ l ꞉ reactor-in &p ,  < < l > > x)
  , λ ascrs scrs m (lt , mt) →
        (λ (l , cnd) → l , ((< l > str) ascrs scrs m (lt , mt) .pr₁ cnd))
      , (λ (l , cnd) → l , ((< l > str) ascrs scrs m (lt , mt) .pr₂ cnd))
```
]
