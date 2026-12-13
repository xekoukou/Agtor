#import "common.typ": *

#show: init-color-my-agda


= Structure properties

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
module Structure-properties (Msg : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
]

/*
```agda
open import Msg-Pred Msg Secret
open import Msg-Pred-properties Msg Secret
open import &-Structure Msg Secret
open import Structure Msg Secret
```
*/

#box-code()[
```agda

module Struct₂ {𝓥} {𝓦} {𝓣} = ΣPred₂ {C = Struct-has-prop 𝓥 𝓦 𝓣} (λ s e → cons-is-non-empty) (λ s e → cons-is-non-empty) 

open Struct₂ public renaming (_||_ to _∣_ ; _&&_ to _&_)
```
]
