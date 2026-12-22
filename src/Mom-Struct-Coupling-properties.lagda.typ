#import "common.typ" : *

#show: init-color-my-agda

= Momentary Structural Coupling Proofs <mom-proofs>


/*
```agda
{-# OPTIONS --safe --without-K --exact-split #-}

open import MLTT.Spartan
open import UF.FunExt

open import PredP
open Pred
open Pred₂
```
*/

```agda
module Mom-Struct-Coupling-properties (Data : 𝓤 ̇) (Secret : 𝓤 ̇  ) where
```
/*
```agda
open import Msg Data Secret
open import Msg-Pred Data Secret
open import &-Structure Data Secret
open import &-Structure-properties Data Secret
open import Structure Data Secret
open import Structure-properties Data Secret
open import Mom-Struct-Coupling Data Secret
open import Structural-Abstraction Data Secret
open import Structural-Complement Data Secret

open ΣPred
```
*/


#box-code()[
```agda
≼&→⊑& : (&a : &-Struct 𝓥 𝓦) → (&b : &-Struct 𝓥' 𝓦') → &a ≼& &b → &a ⊑& &b
≼&→⊑& &a &b (meq , aeq) &c (inl (mb , &pr→)) = let (ma , c) = meq mb in inl (ma , (λ m abs → &pr→ m (c m abs)))
≼&→⊑& &a &b (meq , aeq) &c (inr (mc , ←&pr)) = inr (mc , λ m cbs → let (bsb , rd) = ←&pr m cbs in aeq bsb m rd)

≼→⊑ : (a : Struct 𝓥 𝓦 𝓣) → (b : Struct 𝓥' 𝓦' 𝓣') → a ≼ b → a ⊑ b
≼→⊑ a b leq ctx ppr &a &c
 = let (&b , &a≼&b) = leq &a
       prbc = ppr &b &c
   in ≼&→⊑& < &a >  < &b > &a≼&b < &c > prbc 

```
]


#box-code()[

```agda

a-interacts-with-aᵀ : (a : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → One-interaction-is-possible a (a ᵀ)
a-interacts-with-aᵀ a Σ&a@(&a , &a∈a) Σ&aᵗ@(&aᵗ , &aᵗ∈aᵗ@(f , exeq))
 = Case bs-picked-from-&a→← of
    λ { (bs2@(bs , is-emitting) , bs∈&a→←a) eq →
          inl
          (((bs , bs∈&a→←a) ,
        λ m m∈bs →
          (bs , exeq .pr₁ (bs , is-reacting) (Σ&a→← , ((ap (λ z → z .pr₁ .pr₂) eq) , ＝→⇐⇒ₚ _ _ (ap (λ z → z .pr₁ .pr₁ .pr₁) (eq ⁻¹))))) , m∈bs))
      ; ((bs , is-reacting) , bs∈&a→←) eq →
         inr
      ((bs , exeq .pr₁ (bs , is-emitting) (Σ&a→← , (((ap (λ z → z .pr₁ .pr₂) eq) , ＝→⇐⇒ₚ _ _ (ap (λ z → z .pr₁ .pr₁ .pr₁) (eq ⁻¹)))))) ,
      λ m m∈bs → bs∈&a→← .pr₁ m m∈bs)
      } where
 open Pred₂'
 &a→← = &-⋁r∈ &a
 &a→←∈a→← : < s⋁r∈ a > &a→←
 &a→←∈a→← = Σ&a , ((λ v z → z) , (λ v z → z))
 Σ&a→← = &a→← , &a→←∈a→←
 bs-picked-from-&a→← = f Σ&a→←
 bs-with-eq : Σ (λ x → x ＝ f Σ&a→←)
 bs-with-eq = bs-picked-from-&a→← , refl

```

]

The proof is based on the assumption that we can remove the imprecative definitions sa as to remain
at the same universe.

#note[Is there a way to simplify this?]

#box-code()[

```agda

-- We need to construct an MType in the same universe.
Rem-impr-⋁r∈ : (a : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) 𝓣) → 𝓤 ⁺ ⊔ 𝓥 ⁺⁺ ⊔ 𝓣 ̇
Rem-impr-⋁r∈ {𝓥 = 𝓥} a = ∀ (&a : Σ < a >) → Σ v ꞉ MType 𝓥 , < v > ⇔ₚ < ⋁r∈ < &a > >

Rem-impr-F⇒&P : (a : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → _
Rem-impr-F⇒&P {𝓥 = 𝓥} a = (f : Fun a) → Σ p ꞉ &-Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) , < F⇒&P f > ⇔ₚ < p >

cb-red⇒c≼bᵀ : (a b : Struct 𝓥 (𝓤 ⊔ 𝓥 ⁺) (𝓤 ⁺ ⊔ 𝓥 ⁺⁺)) → Rem-impr-⋁r∈ a → Rem-impr-F⇒&P (s⋁r∈ a) → One-interaction-is-possible a b → b ≼ (a ᵀ)
cb-red⇒c≼bᵀ {𝓥 = 𝓥} a b cond condf red-a-b &b = &aᵀ , d , d2 where
 a→← = s⋁r∈ a
 G : (&a→← : Σ < a→← >) → (k : (Σ < < &a→← > >)) → 𝓤 ⊔ 𝓥 ⁺ ̇
 G &a→← ((e , is-reacting) , v) = ∃-emitter-at  < &b >  covered-by < < &a→← .pr₂ > >
 G &a→← ((e , is-emitting) , v) = e has-covering-at < &b >
 f : (&a→← : Σ < a→← >) → Σ (G &a→←)
 f &a→← = l2 l1 where
  &v = < &a→← >
  &a = < &a→← .pr₂ >
  &v⇔ₚa→←a-&a = &a→← .pr₂ .pr₂

  l1 : &-One-interaction-is-possible < &a > < &b >
  l1 = red-a-b &a &b
  
  l2 : &-One-interaction-is-possible < &a > < &b > → _
  l2 (inl (mΣ&a@(bs , bs₀∈&a) , ms-red)) = ((bs , is-emitting) , &v⇔ₚa→←a-&a .pr₂ _ bs₀∈&a) , ms-red
  l2 (inr (mΣ&b@(bs , bs₀∈&b) , ms-red)) = ((cond &a .pr₁ , is-reacting) ,  &v⇔ₚa→←a-&a .pr₂ _ h) , ((bs , bs₀∈&b) , ms-red) where
   h : < &-⋁r∈ < &a > > (cond &a .pr₁ , is-reacting )
   h = cond &a .pr₂
 &aᵀ : Σ < a ᵀ >
 &aᵀ = condf (λ &a→← → f &a→← .pr₁) .pr₁ , (λ &a→← → f &a→← .pr₁) , condf (λ &a→← → f &a→← .pr₁) .pr₂
 d : (bsa : emitter-in < &aᵀ >) →
      Σ bsb ꞉ emitter-in < &b > , < < bsb > > ⇒ₚ < < bsa > >
 d q@(bs , bs₀∈p) = h where
 -- I used "F⇒&P f ⇔ₚ < o >" to get that
  <f> = (λ &a→← → f &a→← .pr₁)
  bs₀∈F⇒&Pf : < F⇒&P <f> > (bs , is-emitting)
  bs₀∈F⇒&Pf = condf (λ &a→← → f &a→← .pr₁) .pr₂ .pr₂ (bs , is-emitting) bs₀∈p
  <f>V : Σ < s⋁r∈ a >
  <f>V = bs₀∈F⇒&Pf .pr₁
  V = < <f>V >
  V∈a→←a-a : < s⋁r∈ a > V
  V∈a→←a-a = <f>V .pr₂
  Σ&a = V∈a→←a-a .pr₁
  V⇔ₚa→←a-&-&a : < V > ⇔ₚ < &-⋁r∈ < Σ&a > >
  V⇔ₚa→←a-&-&a = V∈a→←a-a .pr₂
  k = < <f> <f>V >
  k∈V : < V > k
  k∈V = <f> <f>V .pr₂
  <fV⇒>=bs₁ : k ＝ₑₗ (bs , is-reacting) 
  <fV⇒>=bs₁ = bs₀∈F⇒&Pf .pr₂
```
]

#box-code()[

```agda
  l : ∀ k → k ＝ < <f> <f>V > → (k∈V : < V > k) → k ＝ₑₗ (bs , is-reacting) → G <f>V (k , k∈V) → Sigma (emitter-in < &b >) (λ bsb → < < bsb > > ⇒ₚ < < q > >)
  l (k , is-reacting) eq k∈V (refl , eq2) (bmΣ , g) = bmΣ , we where
   we : < < bmΣ > > ⇒ₚ < bs >
   we msg ww = eq2 .pr₂ msg (l2 .pr₂ msg l1) where
    l1 : < ⋁r∈ < Σ&a > > msg
    l1 = g msg ww
    vλ : _
    vλ = cond Σ&a .pr₁
    msg∈vλ = cond Σ&a .pr₂ .pr₂ msg l1
    l2 : < k > ⇔ₚ < ⋁r∈ < Σ&a > >
    l2 = V⇔ₚa→←a-&-&a .pr₁ (k , is-reacting) k∈V
  h = l k refl k∈V <fV⇒>=bs₁ (f <f>V .pr₂)
 d2 : (bsa : reactor-in < &aᵀ >) → < bsa > has-covering-at < &b >
 d2 q@(bs , bs₁∈p) = h where
  <f> = (λ &a→← → f &a→← .pr₁)
  bs₀∈F⇒&Pf : < F⇒&P <f> > (bs , is-reacting)
  bs₀∈F⇒&Pf = condf (λ &a→← → f &a→← .pr₁) .pr₂ .pr₂ (bs , is-reacting) bs₁∈p
  <f>V : Σ < s⋁r∈ a >
  <f>V = bs₀∈F⇒&Pf .pr₁
  V = < <f>V >
  V∈a→←a-a : < s⋁r∈ a > V
  V∈a→←a-a = <f>V .pr₂
  Σ&a = V∈a→←a-a .pr₁
  V⇔ₚa→←a-&-&a : < V > ⇔ₚ < &-⋁r∈ < Σ&a > >
  V⇔ₚa→←a-&-&a = V∈a→←a-a .pr₂
  k = < <f> <f>V >
  k∈V : < V > k
  k∈V = <f> <f>V .pr₂
  <fV⇒>=bs₁ : k ＝ₑₗ (bs , is-emitting) 
  <fV⇒>=bs₁ = bs₀∈F⇒&Pf .pr₂
  l : ∀ k → k ＝ < <f> <f>V > → (k∈V : < V > k) → k ＝ₑₗ (bs , is-emitting) → G <f>V (k , k∈V) → < q > has-covering-at < &b >
  l (k , is-emitting) eq k∈V (refl , eq2) g = we where
   we : (msg : _) → < bs > msg → < ⋁r∈ < &b > > msg
   we = λ msg z → g msg (eq2 .pr₁ msg z)

  h = l k refl k∈V <fV⇒>=bs₁ (f <f>V .pr₂)

```

]
