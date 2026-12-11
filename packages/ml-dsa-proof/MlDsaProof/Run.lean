import MlDsaProgram
import LeanSVM.Verify.Memory

/-!
# Running programs step by step

`SolanaM` is a state monad over `SvmState`. These lemmas run the head of a `do` block one action
at a time, without unfolding `SolanaM.bind` into a `match`: a load hands its value to the
continuation, a store hands it the written state. Rewriting only the head keeps the proof terms
linear in the program's length.
-/

open LeanSVM

namespace MlDsaProof

theorem bind_loadU64 {β} (p o : UInt64) (f : UInt64 → SolanaM β) (s : SvmState) :
    (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl
theorem bind_loadU32 {β} (p o : UInt64) (f : UInt32 → SolanaM β) (s : SvmState) :
    (loadU32 p o >>= f) s = f (s.readU32 (p + o)) s := rfl
theorem bind_loadU8 {β} (p o : UInt64) (f : UInt8 → SolanaM β) (s : SvmState) :
    (loadU8 p o >>= f) s = f (s.readU8 (p + o)) s := rfl
theorem bind_storeU64 {β} (p o v : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU64 p o v >>= f) s = f () (s.writeU64 (p + o) v) := rfl
theorem bind_storeU32 {β} (p o : UInt64) (v : UInt32) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU32 p o v >>= f) s = f () (s.writeU32 (p + o) v) := rfl
theorem bind_storeU8 {β} (p o : UInt64) (v : UInt8) (f : Unit → SolanaM β) (s : SvmState) :
    (storeU8 p o v >>= f) s = f () (s.writeU8 (p + o) v) := rfl
theorem storeU64_run (p o v : UInt64) (s : SvmState) :
    storeU64 p o v s = .ok () (s.writeU64 (p + o) v) := rfl
theorem storeU32_run (p o : UInt64) (v : UInt32) (s : SvmState) :
    storeU32 p o v s = .ok () (s.writeU32 (p + o) v) := rfl
theorem storeU8_run (p o : UInt64) (v : UInt8) (s : SvmState) :
    storeU8 p o v s = .ok () (s.writeU8 (p + o) v) := rfl
theorem pure_run {α} (a : α) (s : SvmState) : (pure a : SolanaM α) s = .ok a s := rfl
theorem bind_pure_run {α β} (a : α) (f : α → SolanaM β) (s : SvmState) :
    ((pure a : SolanaM α) >>= f) s = f a s := rfl
theorem bind_assoc_run {α β γ} (m : SolanaM α) (g : α → SolanaM β) (f : β → SolanaM γ)
    (s : SvmState) : ((m >>= g) >>= f) s = (m >>= fun x => g x >>= f) s := by
  show SolanaM.bind (SolanaM.bind m g) f s = SolanaM.bind m (fun x => SolanaM.bind (g x) f) s
  unfold SolanaM.bind; cases m s <;> rfl
/-- An action that succeeds hands its result and state to the continuation. -/
theorem bind_ok {α β} {m : SolanaM α} {s s' : SvmState} {a : α} (h : m s = .ok a s')
    (f : α → SolanaM β) : (m >>= f) s = f a s' := by
  show SolanaM.bind m f s = f a s'
  unfold SolanaM.bind; rw [h]
/-- An action that fails fails the whole block. -/
theorem bind_err {α β} {m : SolanaM α} {s s' : SvmState} {e : UInt64} (h : m s = .err e s')
    (f : α → SolanaM β) : (m >>= f) s = .err e s' := by
  show SolanaM.bind m f s = .err e s'
  unfold SolanaM.bind; rw [h]

/-- The `then` branch of an `if` whose condition is true. -/
theorem ite_pos' {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : c) : ite c t e = t := by
  simp [h]
/-- The `else` branch of an `if` whose condition is false. -/
theorem ite_neg' {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : ¬ c) : ite c t e = e := by
  simp [h]
theorem dite_pos' {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := by simp [h]
theorem dite_neg' {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    dite c t e = e h := by simp [h]

/-! ### Arrays read at a known index -/

theorem getElem!_map_range {α} [Inhabited α] (f : Nat → α) (n i : Nat) (h : i < n) :
    ((List.range n).toArray.map f)[i]! = f i := by
  simp [h]

theorem getElem!_set!_ne {α} [Inhabited α] (A : Array α) (k i : Nat) (v : α) (h : i ≠ k) :
    (A.set! k v)[i]! = A[i]! := by
  simp only [Array.set!, Array.setIfInBounds]
  split
  · simp [getElem!_def, h.symm]
  · rfl

theorem getElem!_set!_same {α} [Inhabited α] (A : Array α) (k : Nat) (v : α) (h : k < A.size) :
    (A.set! k v)[k]! = v := by
  simp [Array.set!, h]

end MlDsaProof
