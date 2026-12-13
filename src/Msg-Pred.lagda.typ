#import "common.typ": *

#show: init-color-my-agda


=== Message Predicates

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

The next thing that we need to define is `message predicates`, ie predicates that filter msgs to
those that have a specific property, for example, have the correct secrets. Since predicates are a
very common construct, we define them at @predicates for any type `A` , and we will use this general
definition here.

#box-code()[
```agda
module Msg-Pred (Data : 𝓤 ̇) (Secret : 𝓤 ̇) where
```
]

/*
```agda
open import Some-Definitions
open import Msg Data Secret
```
*/

One property we are interested is that our predicate is symmetric, meaning that the authentication
ignores the order of the secrets. #note([I do not really know if this is useful. I doubt we will
ever use it.])

#box-code()[
```agda
Msg-Pred-is-Sym : ∀ 𝓥 → (Msg Pred 𝓥) Pred (𝓤 ⊔ 𝓥)
Msg-Pred-is-Sym 𝓥 P = (∀ ascrs scrs x → scrs ⊃ ascrs × ascrs ⊃ scrs
                       → P (ascrs , x) ⇔ (P (scrs , x)))
```
]

Our msg predicates thus need to be symmetric and from now on we will call them `MType`s.

#box-code()[
```agda
MType : ∀ 𝓥 → 𝓤 ⊔ 𝓥 ⁺ ̇
MType 𝓥 = Σ (Msg-Pred-is-Sym 𝓥)

_symm : (bs : MType 𝓥)
 → (ascrs scrs : List Secret) (x : Content) →  (scrs ⊃ ascrs) × (ascrs ⊃ scrs)
 → < bs > (ascrs , x) ⇔ < bs > (scrs , x)
_symm bs = bs .pr₂
```
]

Also , from @msg-pred-prop :

#box-code()[
```
module MType₂ {𝓥} = ΣPred₂ {C = Msg-Pred-is-Sym 𝓥} sym-is-||ₚ-closed sym-is-&&ₚ-closed
open MType₂ public renaming (_||_ to _∨_ ; _&&_ to _∧_)
```
]
