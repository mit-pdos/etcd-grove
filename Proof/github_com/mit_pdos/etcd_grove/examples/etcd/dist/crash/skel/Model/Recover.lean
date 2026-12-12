/- Lean-first (no Rocq counterpart).

**K1: the pure `recover` and theorem (2) (skeleton, d4 hSC, 2026-12-11).** After a crash, `recover` reads the
member's abstract durable state (design §1 "Recovery function"): fresh if the WAL has no `Save` (`Exist` false or
`Unsaved`, `bootstrap.go:76-101`); otherwise raft's durable state `σ` (the last read-back state the crash kept, I-R)
and the backend `RecoverSnapshotBackend` picks (`backend.go:109-125`: `db` if at least the WAL's newest valid
snapshot record, else `<j>.snap.db`). `recover_ok`: that backend exists (I-S), is an `Img` (I-B), is at or above the
WAL's snapshot, and catch-up and replay (`bootstrap.go:751-842`, `server.go:1945-1952`) bring it to the image of the
committed log up to `max ci commit`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Node

@[expose] public section

set_option autoImplicit false

namespace Perennial.EtcdGrove.Skel.Model

variable (P : Params)

/-- **The member's abstract durable state** (design §1 `MemberDur`; `R/Abs.lean:156`): a first start, or an image
(raft's durable state and the backend). -/
inductive MemberDur where
  | fresh
  | image (σ : RS P) (D : Data P)

/-- **`RecoverSnapshotBackend`'s choice** (`backend.go:109-125`, I-S): `db` if at least the snapshot `j`, else
`<j>.snap.db` (`none`: Go panics, `DBFilePath` fails; `recover_ok` excludes it). -/
def recoverD (σ : RS P) (d : DataAbs P) : Option (Data P) :=
  match d.db with
  | some D => if σ.snapIdx ≤ D.ci then some D else d.snaps σ.snapIdx
  | none => none

open Classical in
/-- **`recover`** (I-F, I-W, design §1). A missing WAL or an empty normalized history gives a fresh start.
Each operation that wrote a record contributes a read-back, even when its value equals the initial state.
Otherwise use the last read-back and the backend selected by `recoverD`. -/
noncomputable def recover : WalAbsG P.Md (RS P) → DataAbs P → Option (MemberDur P)
  | .none, _ => some .fresh
  | .made _ H _, d =>
    if allBlank P H then some .fresh else
    match H.getLast? with
    | none => some .fresh
    | some σ => (recoverD P σ d).map (MemberDur.image σ)

section recoverEqs
variable {P}

theorem recover_made_of_blank {md : P.Md} {H : List (RS P)} {m : Nat} {d : DataAbs P} (hb : allBlank P H) :
    recover P (.made md H m) d = some .fresh := by
  simp [recover, hb]

theorem recover_made_of_notBlank {md : P.Md} {H : List (RS P)} {m : Nat} {d : DataAbs P} (hb : ¬ allBlank P H) :
    recover P (.made md H m) d =
      match H.getLast? with
      | none => some .fresh
      | some σ => (recoverD P σ d).map (MemberDur.image σ) := by
  simp [recover, hb]

end recoverEqs

/-- **Replay** (`server.go:1945-1991` from the backend's `ci`, entries of the WAL): `n` entries after index `lo`,
read from `ent`. -/
def replayN (ent : Nat → Option P.Ent) : P.KV → Nat → Nat → P.KV
  | kv, _, 0 => kv
  | kv, lo, n + 1 =>
    match ent (lo + 1) with
    | some e => replayN ent (P.applyE kv e) (lo + 1) n
    | none => kv

section lemmas
variable {P}

/-- Replay of committed entries over an image gives the image. -/
theorem replayN_img {C : List P.Ent} (ent : Nat → Option P.Ent) :
    ∀ (n lo : Nat) (kv : P.KV), P.kvEq kv (img P (C.take lo)) →
      (∀ k, lo < k → k ≤ lo + n → ent k = C[k - 1]?) → lo + n ≤ C.length →
      P.kvEq (replayN P ent kv lo n) (img P (C.take (lo + n)))
  | 0, lo, kv, hkv, _, _ => hkv
  | n + 1, lo, kv, hkv, hent, hlen => by
    have hlt : lo < C.length := by omega
    have he : ent (lo + 1) = C[lo]? := by simpa using hent (lo + 1) (by omega) (by omega)
    obtain ⟨e, hCe⟩ : ∃ e, C[lo]? = some e := ⟨C[lo], List.getElem?_eq_getElem hlt⟩
    rw [hCe] at he
    simp only [replayN, he]
    have ih := replayN_img ent n (lo + 1) (P.applyE kv e)
      (by rw [take_succ_of_get hCe, img_append]; exact P.kvEq_apply _ _ _ hkv)
      (fun k h1 h2 => hent k (by omega) (by omega)) (by omega)
    rwa [show lo + 1 + n = lo + (n + 1) by omega] at ih

end lemmas

section thm
variable {P}

/-- **Theorem (2), at any node**: at a node satisfying `NodeInv` (in particular after `crash`, at rest: `crash_rest`), `recover` is fresh when every read-back state of the WAL is blank, and otherwise an image whose
raft state `σ` is the WAL's durable state (its last read-back state, I-R) with I-W, whose backend `D` is an `Img`
(I-B) at or above `σ`'s snapshot (I-S, the `.snap.db` exists when needed), and replay of `σ`'s entries from `D`'s
consistent index to `σ`'s commit gives the image of the committed log up to `max D.ci σ.commit` (when `D.ci` is
above the commit the catch-up raises the commit to it, `bootstrap.go:775-842`, and nothing is replayed). -/
theorem recover_ok {n : Node P} (h : NodeInv P n) :
    (allBlank P (hist n.w) → recover P n.w n.d = some .fresh) ∧
    ∀ σ, (hist n.w).getLast? = some σ → ¬ allBlank P (hist n.w) → ∃ D, recover P n.w n.d = some (.image σ D) ∧
      walOk P n.C σ ∧ Img P n.C D ∧ σ.snapIdx ≤ D.ci ∧
      P.kvEq (replayN P σ.ent D.kv D.ci (σ.commit - D.ci)) (img P (n.C.take (max D.ci σ.commit))) := by
  refine ⟨fun hH => ?_, fun σ hσ hnb => ?_⟩
  · rcases hw : n.w with _ | ⟨md, H, m⟩
    · rfl
    · rw [hw] at hH; simp only [hist] at hH; simp [recover, hH]
  · have hσH : σ ∈ hist n.w := List.mem_of_getLast? hσ
    have hwσ := h.iW σ hσH
    obtain ⟨D0, hD0⟩ := Option.ne_none_iff_exists'.mp (h.born hnb)
    -- the chosen backend
    have hpick : ∃ D, recoverD P σ n.d = some D ∧ Img P n.C D ∧ σ.snapIdx ≤ D.ci := by
      simp only [recoverD, hD0]
      split
      · exact ⟨D0, rfl, h.iB D0 (.inl hD0), by assumption⟩
      · rename_i hlt
        have hav : dbOK P n.d σ.snapIdx := by
          rcases hwσ.2.2.1 with h0 | hm
          · exact .inl fun D _ => by omega
          · exact h.iS σ hσH _ hm
        rcases hav with hall | ⟨Ds, hs⟩
        · exact absurd (hall D0 (.inl hD0)) hlt
        · exact ⟨Ds, hs, (h.iBs _ Ds hs).1, (h.iBs _ Ds hs).2⟩
    obtain ⟨D, hD, hI, hsi⟩ := hpick
    refine ⟨D, ?_, hwσ, hI, hsi, ?_⟩
    · rcases hw : n.w with _ | ⟨md, H, m⟩
      · rw [hw] at hσ; cases hσ
      · rw [hw] at hσ hnb; simp only [hist] at hσ hnb; simp [recover, hσ, hD, hnb]
    · obtain ⟨hcC, hsc, -, hent⟩ := hwσ
      have := replayN_img (C := n.C) σ.ent (σ.commit - D.ci) D.ci D.kv hI.2.1
        (fun k h1 h2 => hent k (by omega) (by omega)) (by have := hI.1; omega)
      rwa [show D.ci + (σ.commit - D.ci) = max D.ci σ.commit by omega] at this

/-- After a crash the node is at rest. -/
theorem crash_rest {n : Node P} {d' : DataAbs P} (hd : dataAbsCrash P n.d d') :
    d'.pend = none ∧ d'.ren = none := by
  rcases hd with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **Theorem (2)**: a crash, then `recover`. From any node satisfying `NodeInv` (theorem (1) keeps it along every
run), a crash leads to a node satisfying `NodeInv` at rest, where `recover_ok` applies. -/
theorem crash_recover {n : Node P} (h : NodeInv P n) (w' : WalAbsG P.Md (RS P)) (d' : DataAbs P)
    (hw : walAbsCrashG n.w w') (hd : dataAbsCrash P n.d d') :
    let n' : Node P := { n with w := w', d := d', run := none }
    (allBlank P (hist n'.w) → recover P n'.w n'.d = some .fresh) ∧
    ∀ σ, (hist n'.w).getLast? = some σ → ¬ allBlank P (hist n'.w) → ∃ D, recover P n'.w n'.d = some (.image σ D) ∧
      walOk P n'.C σ ∧ Img P n'.C D ∧ σ.snapIdx ≤ D.ci ∧
      P.kvEq (replayN P σ.ent D.kv D.ci (σ.commit - D.ci)) (img P (n'.C.take (max D.ci σ.commit))) :=
  recover_ok (step_inv h (.crash n w' d' hw hd))

end thm

end Perennial.EtcdGrove.Skel.Model
