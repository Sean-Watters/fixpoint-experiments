-- {-# OPTIONS --rewriting #-}
module Type.Base where

open import Data.Nat
open import Data.String
open import Data.Product
open import Data.Vec as Vec
open import Data.Vec.Snoc
open import Data.Thinning.Base as Thin
open Thin.Fin

-- open import Rewrite.Plus

data Named (F : ℕ → Set) (n : ℕ) : Set where
  _≔_ : (name : String) → F n → Named F n




data Ty (n : ℕ) : Set where
-- Base types ⊥ and ⊤
  `0` `1` : Ty n

-- N-ary coproduct
  `⨄` : ∀ {l} → Vec (Named Ty n) l → Ty n

-- N-ary (non-dependent) coproduct
  ``×`` : ∀ {l} → Vec (Named Ty n) l → Ty n

-- -- N-ary Σ-types; using telescopes rather than lists allows later elements to depend on earlier ones.
--   `Σ` : ∀ {l} → Telescope (Named Ty) n l → Ty n

-- LFP and GFP (variable binders)
  `μ`_ `ν`_ : Ty (suc n) → Ty n

-- Fixpoint variables
  `var` : Fin n → Ty n

-- Binary sum
_`+`_ : ∀ {n} → Named Ty n → Named Ty n → Ty n
l `+` r = `⨄` ([] -, l -, r)

-- Non-dependent binary product
_`×`_ : ∀ {n} → Named Ty n → Named Ty n → Ty n
l `×` r = ``×`` ([] -, l -, r)

-- Dependent binary product
-- `Σ₂` : ∀ {n} → Named Ty n → Named Ty (suc n) → Ty n
-- `Σ₂` A B = `Σ` {l = 2} ([] -, A -, B)

infixl 20 _`+`_
infixl 20 _`×`_
infix 0 `μ`_
infix 0 `ν`_


-- Telescopes are vectors of elements of a ℕ-indexed family F, where the index of the elements stored
-- in the vector increse telescopically. You could generalise this to more interesting scopes than ℕ,
-- of course.
data Context : ℕ → Set where
  [] : Context 0
  tcons : ∀ {n} → Named Ty n → Context n → Context (suc n)

-- For some reason you can only overload names if theyre both constructors or both pattern synonyms, so
-- we have to do it this way in order to have the pattern synonym for lists
pattern _-,_ sx x = tcons x sx


infixl 20 _-,_
