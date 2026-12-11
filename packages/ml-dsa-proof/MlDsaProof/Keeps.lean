import MlDsaProof.Compare
import MlDsaProof.Ball

/-!
# Regions a run leaves alone

`Keeps a n s s'`: the bytes `a … a + n − 1` are the same in `s'` as in `s`. Every step lemma
states the memory it may change in its own form (`SpongeFrame`, `Outside`, `FrameExcept`,
`BallFrame`); each converts to `Keeps` for a region clear of it, and `Keeps` carries polynomials,
the zetas table, the hint and byte strings across.
-/

open LeanSVM MlDsa MlDsaProgram

namespace MlDsaProof

def Keeps (a : UInt64) (n : Nat) (s s' : SvmState) : Prop :=
  ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → s'.mem x = s.mem x

theorem Keeps.refl (a : UInt64) (n : Nat) (s : SvmState) : Keeps a n s s := fun _ _ _ => rfl

theorem Keeps.trans {a : UInt64} {n : Nat} {s1 s2 s3 : SvmState} (h12 : Keeps a n s1 s2)
    (h23 : Keeps a n s2 s3) : Keeps a n s1 s3 :=
  fun x h1 h2 => (h23 x h1 h2).trans (h12 x h1 h2)

theorem Keeps.sub {a b : UInt64} {m n : Nat} {s s' : SvmState} (h : Keeps a m s s')
    (hb : a.toNat ≤ b.toNat ∧ b.toNat + n ≤ a.toNat + m) : Keeps b n s s' :=
  fun x h1 h2 => h x (by omega) (by omega)

theorem keeps_sponge {a : UInt64} {n : Nat} {s s' : SvmState} (h : SpongeFrame s s')
    (hd : a.toNat + n ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ a.toNat) : Keeps a n s s' :=
  fun x h1 h2 => h x (by omega)

theorem keeps_outside {a b : UInt64} {m n : Nat} {s s' : SvmState} (h : Outside b m s s')
    (hd : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) : Keeps a n s s' :=
  fun x h1 h2 => h x (by omega)

theorem keeps_frameExcept {a : UInt64} {n lo hi : Nat} {s s' : SvmState} (h : FrameExcept lo hi s s')
    (hd : a.toNat + n ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ a.toNat)
    (hd2 : a.toNat + n ≤ lo ∨ hi ≤ a.toNat) : Keeps a n s s' :=
  fun x h1 h2 => h x (by omega) (by omega)

theorem keeps_ball {a c : UInt64} {n : Nat} {s s' : SvmState} (h : BallFrame c s s')
    (hd : a.toNat + n ≤ SP.toNat ∨ SP.toNat + SPONGE_REGION ≤ a.toNat)
    (hd2 : a.toNat + n ≤ c.toNat ∨ c.toNat + 1024 ≤ a.toNat)
    (hd3 : a.toNat + n ≤ Heap.SIGNS.toNat ∨ Heap.SIGNS.toNat + 16 ≤ a.toNat) : Keeps a n s s' :=
  fun x h1 h2 => h x (by omega) (by omega) (by omega)

theorem Keeps.readBytes {a : UInt64} {n : Nat} {s s' : SvmState} (h : Keeps a n s s')
    (hnw : a.toNat + n ≤ 2 ^ 64) : s'.readBytes a n = s.readBytes a n :=
  (readBytes_congr hnw (fun x h1 h2 => (h x h1 h2).symm)).symm

theorem Keeps.polyIs {p : UInt64} {s s' : SvmState} {P : Poly} (h : Keeps p 1024 s s')
    (hp : p.toNat + 1024 ≤ 2 ^ 64) (hP : PolyIs s p P) : PolyIs s' p P :=
  fun j hj => by rw [coeff_congr hp (fun x h1 h2 => h x h1 h2) j hj]; exact hP j hj

theorem Keeps.zetas {s s' : SvmState} (h : Keeps Heap.ZETAS 1024 s s') (hz : ZetasIs s Heap.ZETAS) :
    ZetasIs s' Heap.ZETAS :=
  fun k hk => by rw [coeff_congr (by decide) (fun x h1 h2 => h x h1 h2) k hk]; exact hz k hk

theorem Keeps.hint {s s' : SvmState} {H : Array (Array Bool)} (h : Keeps Heap.HINT 1024 s s')
    (hH : HintIs s Heap.HINT H) : HintIs s' Heap.HINT H := by
  have hH0 : Heap.HINT.toNat = 12884910400 := by decide
  intro i hi j hj
  have hx : (Heap.HINT + (256 * i + j).toUInt64).toNat = Heap.HINT.toNat + (256 * i + j) := by
    rw [UInt64.toNat_add Heap.HINT, toNat_small (by omega)]; rw [hH0]; omega
  rw [h _ (by rw [hx]; omega) (by rw [hx]; omega)]
  exact hH i hi j hj

end MlDsaProof
