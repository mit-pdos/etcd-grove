/-
**A growing `WriteAt` of a file in the inode-keyed crash invariant with a client resource** (`csInvIR`,
`Proof/os/CrashStIR.lean`), from the local caller's part `csOwnIL` and the caller's half of every byte
of the file: a write that starts inside the file (`off ≤ size`) and may end past it, of at most `maxRW`
(1 GiB) bytes, below `maxBytes`. The caller shows `Ok` of every state the model's loop may pass
through (`WReach`), idle and with an attempt in flight; it gets back the state reached and its half
of all of that state's bytes (the bytes the write added past the old end included). Every error arm
witnesses that the file system can fail (`¬ FsNoErr`). The call keeps `R`. bbolt's crash-mode
`DB.init` (B7) writes its four pages this way over a file of at most four pages. Proved in
`Proof/os/CrashStILG.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.os.CrashStILR

@[expose] public section

noncomputable section

namespace Perennial

open Fs

namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [os.Assumptions] in
/-- See the file header. -/
abbrev os.File.WriteAt.specCrashILGR : Prop :=
  ∀ {A : Type} [Pos.Countable A] (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (data : List w8) (dqs : DFrac) (off : w64) (dq : DFrac) (d : OsFd) (N : Namespace) (i : Ino)
    (γ γa γc : GName) (Ok : A → CSt → Prop) (R : A → IProp GF) [∀ a, Timeless (R a)] (a : A)
    (m : OsMeta) (bs : List ByteG),
  d.ino = i → d.writable = true → 0 ≤ off.toInt → off.toNat ≤ m.size →
  off.toNat + data.length ≤ maxBytes → off.toNat + data.length < 2 ^ 63 → 0 < data.length →
  data.length ≤ 0x40000000 → ↑osN ⊆ (⊤ : CoPset) \ ↑N →
  (∀ nn m' bs', WReach m bs off.toNat data nn m' bs' →
    Ok a ⟨m', bs', 0, 0, .idle⟩ ∧ (nn < data.length → ∀ t n,
      PwFresh m' bs' (off.toNat + nn) (data.drop nn) n →
      Ok a ⟨m', bs', 0, 0, .write t (off.toNat + nn) (data.drop nn) n⟩)) →
  {{ osInv (GF := GF) ∗ csInvIR (GF := GF) N i γ γa γc Ok R ∗ os.ownFile (GF := GF) f fd name dqf ∗
      sl ↦*{dqs} data ∗ osFd (GF := GF) fd dq d ∗
      csOwnIL (GF := GF) i γ γa ⟨m, bs, 0, 0, .idle⟩ a ∗
      osBytes (GF := GF) i 0 (DFrac.own (1 : Qp).half) bs ∗
      mcellsAny (GF := GF) m.maps off.toNat (off.toNat + data.length) }}
    (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"WriteAt")) (Val #sl))
      (Val #off))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗ osFd fd dq d ∗
      mcellsAny m.maps off.toNat (off.toNat + data.length) ∗
      ∃ (nn : Nat) (m' : OsMeta) (bs' : List ByteG),
        ⌜WReach m bs off.toNat data nn m' bs' ∧
          ((n = W64 data.length ∧ err = interface.nil ∧ nn = data.length ∧
              off.toNat + data.length ≤ m'.size ∧
              ∀ i < data.length, (bs'[off.toNat + i]?).map Prod.fst = data[i]?) ∨
           (n = W64 0 ∧ err ≠ interface.nil ∧ ¬ FsNoErr))⌝ ∗
        csOwnIL i γ γa ⟨m', bs', 0, 0, .idle⟩ a ∗
        osBytes i 0 (DFrac.own (1 : Qp).half) bs' }}

end spec

end EtcdGrove
end Perennial
