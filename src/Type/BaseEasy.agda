module Type.BaseEasy where

open import Data.Nat
open import Data.Product
open import Data.Fin

data Ty (n : ℕ) : Set where
  `0` `1` : Ty n
  _`+`_ _`×`_ : (l r : Ty n) → Ty n
  `μ`_ `ν`_ : Ty (suc n) → Ty n
  `var` : Fin n → Ty n

infixl 20 _`+`_
infixl 20 _`×`_
infix 0 `μ`_
infix 0 `ν`_

-- Telescopes are vectors of elements of a ℕ-indexed family F, where the index of the elements stored
-- in the vector increse telescopically. You could generalise this to more interesting scopes than ℕ,
-- of course.
data Context : ℕ → Set where
  [] : Context 0
  tcons : ∀ {n} → Ty n → Context n → Context (suc n)

-- For some reason you can only overload names if theyre both constructors or both pattern synonyms, so
-- we have to do it this way in order to have the pattern synonym for lists
pattern _-,_ sx x = tcons x sx

infixl 20 _-,_
