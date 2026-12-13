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
_is-reacting : EType 𝓥 → 𝓤₀ ̇
(_ , is-reacting) is-reacting = 𝟙
(_ , is-emitting) is-reacting = 𝟘

_is-emitting : EType 𝓥 → 𝓤₀ ̇
(_ , is-reacting) is-emitting = 𝟘
(_ , is-emitting) is-emitting = 𝟙

_＝ₑₗ_ : ∀ {𝓥} → (x y : EType 𝓥) → 𝓤 ⊔ 𝓥 ̇
x ＝ₑₗ y = (x str ＝ y str) × (< < y > > ⇔ₚ < < x > >)

module &-Struct₂ {𝓥} {𝓦} = ΣPred₂ {C = &-has-prop 𝓥 𝓦} (λ s e → cons-is-non-empty) (λ s e → cons-is-non-empty)

open &-Struct₂ public
```
]
