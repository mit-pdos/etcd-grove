/-
**The snapshot directory's no-directory fact across the prefix's steps** (F1 option 2, phase B, 2026-12-04; for
`bootstrapSnapDirClean.spec`, `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapSnapDirClean.lean`). Pure lemmas
about `snap.snapDirOwnAt`'s fact (`Proof/.../api/snap/Defs.lean`): no name of the claim but `.touch` is a directory
after any crash keeping the claim's entries below a committed bound `n`.

* `noDirAt h J n`: the fact, at the claim's directory `J` and history `h`.
* `noDirAt_log`: a logged entry keeps it when no name it writes (but `.touch`) holds a directory right after it
  (an unlink: `noDirAt_log_remove`; a create of `.touch`: `noDirAt_log_touch`).
* `noDirAt_cur`: with the claim's coherence (`HistCoh`), no current entry but `.touch`'s is a directory (what an
  `rmdir` of such a name needs: `wp_osRmdirSN_none`).

Lean-first; defs tier.
-/
module

public import GooseLang.Ext.Fs.TreeSharedCoh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Fs

variable [GooseExts]

/-- **`snap.snapDirOwnAt`'s no-directory fact** at the claim's directory `J`, history `h` and committed bound `n`. -/
def noDirAt (h : NamesH) (J : Ino) (n : Nat) : Prop :=
  ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
    ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ J' : Ino, h.valAfter J K b ≠ some (.dir J')

/-- **A logged entry keeps the fact** when every name of the claim but `.touch` it writes holds no directory right
after it (`c`, the claim's names after the entry). -/
theorem noDirAt_log (h : NamesH) (J : Ino) (n x : Nat) (e : LogEntry) (c : Ents) (hh : noDirAt h J n)
    (hc : ∀ b, (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" → e.op.Writes J b →
      ∀ J', c !! b ≠ some (.dir J')) :
    noDirAt (h.log x e c) J n := by
  classical
  intro b hb ht K hK J'
  have hK' : ∀ xe ∈ h.ents, xe.1 < n → K xe.1 :=
    fun xe hxe => hK xe (by simp only [NamesH.log]; exact List.mem_append_left _ hxe)
  unfold NamesH.valAfter NamesH.log
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hw : K x ∧ e.op.Writes J b
  · rw [if_pos (by simpa using hw)]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    exact hc b hb ht hw.2 J'
  · rw [if_neg (by simpa using hw), List.append_nil]
    exact hh b hb ht K hK' J'

/-- An unlink of the name `b0` keeps the fact: `b0` is gone after it, and it writes nothing else. -/
theorem noDirAt_log_remove (h : NamesH) (J : Ino) (n x : Nat) (b0 : GoString) (nd : Node) (s0 : Nat)
    (c : Ents) (hh : noDirAt h J n) (hc : c !! b0 = none) :
    noDirAt (h.log x ⟨.remove J b0 nd, s0⟩ c) J n := by
  refine noDirAt_log h J n x _ c hh ?_
  intro b _ _ hw J' hcb
  have hb : b = b0 := by
    rcases hw with hw | ⟨_, _, hw⟩
    · simp [MetaOp.slots] at hw; first | exact hw.2 | exact hw
    · cases hw
  subst hb
  rw [hc] at hcb; cases hcb

/-- An entry writing only `.touch` keeps the fact (the fact leaves `.touch` out). -/
theorem noDirAt_log_touch (h : NamesH) (J : Ino) (n x : Nat) (e : LogEntry) (c : Ents) (hh : noDirAt h J n)
    (he : ∀ b, e.op.Writes J b → b = go!".touch") :
    noDirAt (h.log x e c) J n :=
  noDirAt_log h J n x e c hh (fun b _ ht hw => absurd (he b hw) ht)

/-- **No current entry of the claim but `.touch`'s is a directory**: the fact at the crash keeping every entry, with
the claim's coherence. -/
theorem noDirAt_cur (h : NamesH) (J : Ino) (n : Nat) (hh : noDirAt h J n)
    (hcoh : HistCoh h J (.except snap.snapDirNames)) (b : GoString)
    (hb : (NameSet.except snap.snapDirNames).Mem b) (ht : b ≠ go!".touch") (J' : Ino) :
    h.cur !! b ≠ some (.dir J') := by
  rw [← hcoh.2 (fun _ => True) (fun _ _ => trivial) b hb]
  exact hh b hb ht (fun _ => True) (fun _ _ _ => trivial) J'

end snapSteps
end EtcdGrove
end Perennial

end
