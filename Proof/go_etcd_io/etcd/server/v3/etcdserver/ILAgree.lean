/- Lean-first (no Rocq counterpart).

**I-L's agreement between the apply protocol and the batch lock: step 0** (v5, "Server and serving proofs", I-L;
`notes/crash-dev/design.md` §2, "I-L, restated per session"). The batch lock's side is the server's `Pr`, `srvPr γr k0
γls v` (`SrvPr.lean`): the lock side's rest view `v` is `restImg` of a committed prefix `A`, with the lock's half of the
counter `γls` at `|A|`. This module is the apply protocol's side, `ilLk γr k0 γls s` at the protocol's state `s`
(`InvApply.lean`'s `ApplyState`): the counter's other half at `n`, the prefix's end `ai0 + n` inside `[eff, p]` (or one
past `p` while an entry's writes are in flight: `ixLinkOk`, the KV mirror's relation), the **identity rows** of `(eff,
p]` over the image model the rest buckets are written in (`ilModel`: the lease table, the rest model from the start
window `k0`, the auth state), and a committed prefix reaching `p` (`ilReach`).

What it shows (step 0's gate): the interleaving "an entry that writes nothing moves `ci` outside the batch lock, the batch
timer commits, the next entry writes" keeps the agreement, and the timer's commit at the stored index `m = ci` finds
the rest part of its certificate at `m` (`il_commit`), with no per-write obligation:

- the skipped entry (`skip_doneR`'s step, `p := i`) leaves an identity row of `ilModel` (`il_skip`);
- `ci := i` outside the lock (`ci_advance_au`) is not read by the link (`il_k`);
- the commit storing `m ∈ [eff, p]` (`commitOk`, what `commit_save_auR` gives) transfers `srvPr`'s `restImg` from `A`
  (whose end is in `[eff, p]`) to the committed prefix reaching `m`: the rows make `ilModel` constant on `[eff, p]`;
- the next entry's post-lock hook (`k := p + 1`, pending) keeps the link (`il_hook`); its writer's update at `Unlock`
  raises the counter to the entry's end, with both halves (`il_write`); its writes' close (`writes_doneR`,
  `p, eff := k`) keeps it (`il_done`);
- `il_noop_timer_write` composes the whole interleaving.

**The boot window's gap** (found here; reported to the coordinator): `restImg`'s second arm (the first start's boot
window, at `A = []` only) does not transfer along an identity row: if the first entry after the window were skipped,
the timer's commit at `m = ai0 + 1` would store `ci = 1` over a boot-window view. `restImg_transfer` and `il_commit`
carry that case as an explicit disjunct (`ilGap`). Go excludes it: at a first start the first entry is the boot log's
first `ConfChangeAddNode`, which `ValidateConfigurationChange` accepts against the empty `members` bucket
(`server/etcdserver/api/membership/cluster.go:306-346` at the pin) and which writes it; the proof's obligation is to
carry that fact to the skip step.

Defs tier: definitions and lemmas over ghost state, no proof of a Go function. Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- (I-L) **The image model the rest buckets are written in**, of a committed prefix `A`: the lease table and the rest
model of `pre ++ A` from the start window `k0`, and the auth state after `A`. `restImg`'s image arm reads nothing else
(`restImgI_congr`). -/
def ilModel (γr : ReadNames) (k0 : Nat) (A : List EntryModel) : LeaseTable × apply.RestM × auth.AuthState :=
  (kvLeases γr.kv (γr.raft.pre ++ A), restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A),
    (srvImgModelOn γr A).2.2.2.2)

/-- (I-L) **`restImg`'s image arm**: the rest buckets but the auth ones as the rest model of `pre ++ A` from `k0`, with
the lease records at some TTLs, and the auth buckets at the auth state after `A`. -/
def restImgI (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (v : GMap GoString backend.BktData) : Prop :=
  bkRestAtNALk γr.kv.lt.mt (kvLeases γr.kv (γr.raft.pre ++ A)) γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A) v ∧
    authBucketsAt (srvImgModelOn γr A).2.2.2.2 v

theorem restImg_iff (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (v : GMap GoString backend.BktData) :
    restImg γr k0 A v ↔ restImgI γr k0 A v ∨ (A = [] ∧ bootWinOk v) := Iff.rfl

/-- The image arm reads only `ilModel`. -/
theorem restImgI_congr {γr : ReadNames} {k0 : Nat} {A B : List EntryModel} {v : GMap GoString backend.BktData}
    (h : ilModel γr k0 A = ilModel γr k0 B) (hA : restImgI γr k0 A v) : restImgI γr k0 B v := by
  unfold ilModel at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold restImgI bkRestAtNALk at *
  rw [← h1, ← h2, ← h3]
  exact hA

/-- (I-L) **The boot window's gap** (module docstring): the view is the first start's boot window at the empty prefix,
and the prefix `B` it is to be certified at is not empty. -/
def ilGap (A B : List EntryModel) (v : GMap GoString backend.BktData) : Prop :=
  A = [] ∧ bootWinOk v ∧ B ≠ []

/-- **`restImg` moves along `ilModel`**, but for the boot window's gap. -/
theorem restImg_transfer {γr : ReadNames} {k0 : Nat} {A B : List EntryModel} {v : GMap GoString backend.BktData}
    (h : ilModel γr k0 A = ilModel γr k0 B) (hA : restImg γr k0 A v) : restImg γr k0 B v ∨ ilGap A B v := by
  rcases hA with hI | ⟨h0, hb⟩
  · exact .inl (.inl (restImgI_congr h hI))
  · by_cases hB : B = []
    · exact .inl (.inr ⟨hB, hb⟩)
    · exact .inr ⟨h0, hb, hB⟩

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-L) **The identity rows of `(eff, p]` over `ilModel`** (persistent): every two committed prefixes ending in
`[eff, p]` have one image model. What the entries the protocol moved `p` past without moving `eff` leave behind. -/
def ilRows (γr : ReadNames) (k0 : Nat) (eff p : Int) : IProp GF :=
  iprop(□ ∀ A : List EntryModel, ∀ B : List EntryModel, srvRLogLb γr.raft A -∗ srvRLogLb γr.raft B -∗
    ⌜eff ≤ uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.raft.ai0 + A.length ≤ p →
      eff ≤ uint.Z γr.raft.ai0 + B.length ∧ uint.Z γr.raft.ai0 + B.length ≤ p →
      ilModel γr k0 A = ilModel γr k0 B⌝)

instance ilRows_persistent (γr : ReadNames) (k0 : Nat) (eff p : Int) :
    Persistent (ilRows (GF := GF) γr k0 eff p) := by
  unfold ilRows; infer_instance

instance ilRows_timeless (γr : ReadNames) (k0 : Nat) (eff p : Int) :
    Timeless (ilRows (GF := GF) γr k0 eff p) := by
  unfold ilRows; infer_instance

/-- (I-L) **A skipped entry's identity row** (persistent): the committed entry at the index `i` leaves `ilModel` as the
prefix one shorter has it. -/
def ilIdRow (γr : ReadNames) (k0 : Nat) (i : Int) : IProp GF :=
  iprop(□ ∀ A : List EntryModel, srvRLogLb γr.raft A -∗ ⌜uint.Z γr.raft.ai0 + A.length = i⌝ -∗
    ⌜ilModel γr k0 A = ilModel γr k0 A.dropLast⌝)

instance ilIdRow_persistent (γr : ReadNames) (k0 : Nat) (i : Int) : Persistent (ilIdRow (GF := GF) γr k0 i) := by
  unfold ilIdRow; infer_instance

instance ilIdRow_timeless (γr : ReadNames) (k0 : Nat) (i : Int) : Timeless (ilIdRow (GF := GF) γr k0 i) := by
  unfold ilIdRow; infer_instance

/-- (I-L) **A committed prefix reaching the index `p`** (persistent). -/
def ilReach (γr : ReadNames) (p : Int) : IProp GF :=
  iprop(∃ B : List EntryModel, srvRLogLb γr.raft B ∗ ⌜p = uint.Z γr.raft.ai0 + B.length⌝)

instance ilReach_persistent (γr : ReadNames) (p : Int) : Persistent (ilReach (GF := GF) γr p) := by
  unfold ilReach; infer_instance

instance ilReach_timeless (γr : ReadNames) (p : Int) : Timeless (ilReach (GF := GF) γr p) := by
  unfold ilReach; infer_instance

/-- (I-L) **The apply protocol's side of the agreement** at its state `s`: the counter `γls`'s other half (`srvPr`
holds one) at `n`, whose prefix end `ai0 + n` is linked to `s` (`ixLinkOk`: in `[eff, p]`, or `p + 1` while the
entry's writes are in flight), the log's start not above `eff`, the identity rows of `(eff, p]` and a committed
prefix reaching `p`. -/
def ilLk (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) : IProp GF :=
  iprop(∃ n : Nat, monoNatAuthOwn γls (1 : Qp).half n ∗
    ⌜ixLinkOk s (uint.Z γr.raft.ai0 + n) ∧ uint.Z γr.raft.ai0 ≤ uint.Z s.eff⌝ ∗
    ilRows γr k0 (uint.Z s.eff) (uint.Z s.p) ∗ ilReach γr (uint.Z s.p))

instance ilLk_timeless (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) :
    Timeless (ilLk (GF := GF) γr k0 γls s) := by
  unfold ilLk; infer_instance

/-- (I-L) **The agreement as the apply protocol's link** (`consInv γ Rw (ilTLink …)`): the boot part is the counter's
half at the empty prefix, the live part `ilLk`. -/
def ilTLink (γr : ReadNames) (k0 : Nat) (γls : GName) : TLink GF :=
  ⟨monoNatAuthOwn γls (1 : Qp).half 0, ilLk γr k0 γls, by infer_instance, fun _ => by infer_instance⟩

/-- The link's log start is not above `eff`. -/
theorem ilLk_ai0 (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) :
    ilLk (GF := GF) γr k0 γls s ⊢ ⌜uint.Z γr.raft.ai0 ≤ uint.Z s.eff⌝ ∗ ilLk γr k0 γls s := by
  iintro Hl
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, ⟨%hok, %h0⟩, #Hrows, #Hrp⟩
  isplitr
  · ipureintro; exact h0
  iunfold ilLk
  iexists n
  iframe Hn Hrows Hrp
  ipureintro; exact ⟨hok, h0⟩

/-! ### The rows' laws -/

/-- Two committed prefixes of one length are one. -/
theorem srvRLogLb_eq_of_len (γr : ReadNames) (A B : List EntryModel) (h : A.length = B.length) :
    srvRLogLb (GF := GF) γr.raft A ∗ srvRLogLb γr.raft B ⊢ ⌜A = B⌝ := by
  iintro ⟨#HA, #HB⟩
  icases srvRLogLb_prefix γr.raft A B $$ [HA HB] with %hc
  · iframe HA HB
  ipureintro
  rcases hc with hc | hc
  · exact hc.eq_of_length h
  · exact (hc.eq_of_length h.symm).symm

/-- **The rows of a single index** `(k, k]`: two committed prefixes ending at `k` are one. -/
theorem ilRows_at (γr : ReadNames) (k0 : Nat) (k : Int) : ⊢ ilRows (GF := GF) γr k0 k k := by
  iunfold ilRows
  iintro !> %A %B #HA #HB
  by_cases hl : A.length = B.length
  · icases srvRLogLb_eq_of_len γr A B hl $$ [HA HB] with %hAB
    · iframe HA HB
    ipureintro; intro _ _; rw [hAB]
  · ipureintro; intro h1 h2; exfalso; apply hl; omega

/-- **The rows grow by a skipped entry's row** (`skip_doneR`'s step): the rows of `(eff, p]` and the identity row of
`i = p + 1` are the rows of `(eff, i]`. -/
theorem ilRows_snoc (γr : ReadNames) (k0 : Nat) (eff p i : Int) (heff : eff ≤ p)
    (hp0 : uint.Z γr.raft.ai0 ≤ p) (hi : i = p + 1) :
    ilRows (GF := GF) γr k0 eff p ∗ ilIdRow γr k0 i ⊢ ilRows γr k0 eff i := by
  iintro ⟨#Hr, #Hid⟩
  iunfold ilRows
  iunfold ilRows at Hr
  iunfold ilIdRow at Hid
  iintro !> %A %B #HA #HB
  ihave #HAd := srvRLogLb_mono γr.raft A.dropLast A (List.dropLast_prefix _) $$ HA
  ihave #HBd := srvRLogLb_mono γr.raft B.dropLast B (List.dropLast_prefix _) $$ HB
  ihave %r1 := Hr $$ %A %B HA HB
  ihave %r2 := Hr $$ %A.dropLast %B HAd HB
  ihave %r3 := Hr $$ %A %B.dropLast HA HBd
  have lA : A.dropLast.length = A.length - 1 := List.length_dropLast
  have lB : B.dropLast.length = B.length - 1 := List.length_dropLast
  by_cases ha : uint.Z γr.raft.ai0 + A.length = i
  · ihave %iA := Hid $$ %A HA %ha
    by_cases hb : uint.Z γr.raft.ai0 + B.length = i
    · icases srvRLogLb_eq_of_len γr A B (by omega) $$ [HA HB] with %hAB
      · iframe HA HB
      ipureintro; intro _ _; rw [hAB]
    · ipureintro; intro _ h2
      rw [iA]; exact r2 (by omega) (by omega)
  · by_cases hb : uint.Z γr.raft.ai0 + B.length = i
    · ihave %iB := Hid $$ %B HB %hb
      ipureintro; intro h1 _
      rw [iB]; exact r3 (by omega) (by omega)
    · ipureintro; intro h1 h2
      exact r1 (by omega) (by omega)

/-! ### The link's steps (one per step of the apply protocol) -/

/-- (`skip_doneR`) **An entry processed with no writes** (`p := i = p + 1`, not pending): its identity row and a
committed prefix reaching it keep the link. -/
theorem il_skip (γr : ReadNames) (k0 : Nat) (γls : GName) (s s' : ApplyState) (i : w64)
    (hp : s.pending = false) (hi : uint.Z i = uint.Z s.p + 1)
    (he' : s'.eff = s.eff) (hp' : s'.p = i) (hpd' : s'.pending = false) :
    ilIdRow (GF := GF) γr k0 (uint.Z i) ∗ ilReach γr (uint.Z i) ∗ ilLk γr k0 γls s ⊢ |==> ilLk γr k0 γls s' := by
  iintro ⟨#Hid, #Hri, Hl⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, ⟨%hok, %h0⟩, #Hrows, #Hrp⟩
  unfold ixLinkOk at hok
  rw [hp] at hok
  have hok' : uint.Z s.eff ≤ uint.Z γr.raft.ai0 + n ∧ uint.Z γr.raft.ai0 + n ≤ uint.Z s.p := by
    rcases hok with h | ⟨h, -⟩
    · exact h
    · cases h
  iunfold ilReach at Hrp
  icases Hrp with ⟨%Bp, -, %hBp⟩
  ihave #Hrows' := ilRows_snoc γr k0 (uint.Z s.eff) (uint.Z s.p) (uint.Z i) (by omega) (by omega) hi $$ [Hrows Hid]
  · iframe Hrows Hid
  imodintro
  iunfold ilLk
  iexists n
  iframe Hn
  rw [he', hp']
  iframe Hrows' Hri
  ipureintro
  unfold ixLinkOk
  rw [he', hp']
  exact ⟨.inl (by omega), by omega⟩

/-- (`ci_advance_au`, `wp_ci_get`, any change of `ci` alone) **The link does not read the consistent index.** -/
theorem il_k (γr : ReadNames) (k0 : Nat) (γls : GName) (s s' : ApplyState)
    (he' : s'.eff = s.eff) (hp' : s'.p = s.p) (hpd' : s'.pending = s.pending) :
    ilLk (GF := GF) γr k0 γls s ⊢ ilLk γr k0 γls s' := by
  unfold ilLk ixLinkOk
  rw [he', hp', hpd']

/-- (`hook_set_auR`) **The post-lock hook** (`k := p + 1`, pending): the link's prefix stays in `[eff, p]`. -/
theorem il_hook (γr : ReadNames) (k0 : Nat) (γls : GName) (s s' : ApplyState) (hp : s.pending = false)
    (he' : s'.eff = s.eff) (hp' : s'.p = s.p) :
    ilLk (GF := GF) γr k0 γls s ⊢ ilLk γr k0 γls s' := by
  iintro Hl
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, ⟨%hok, %h0⟩, #Hrows, #Hrp⟩
  iunfold ilLk
  iexists n
  iframe Hn
  rw [he', hp']
  iframe Hrows Hrp
  ipureintro
  unfold ixLinkOk at hok ⊢
  rw [hp] at hok
  rw [he', hp']
  refine ⟨?_, h0⟩
  rcases hok with h | ⟨h, -⟩
  · exact .inl h
  · cases h

/-- (the writer's update at `Unlock`, inside the entry's session: pending, `k = p + 1`) **An entry's writes raise the
agreement to the entry's end**: from the lock side's `srvPr` at the session-start view `v0` and the link, with the
committed prefix `C` reaching the entry (`ai0 + |C| = p + 1`) and the writer's law (`hW`: the view `v1` is `v0` with
the entry's rest writes; `hW'`: a second update of the same session), the lock side's `srvPr` at `v1` with the counter
at `|C|` (both halves), and the link at the same state, now in its pending arm (`p + 1`). `hng`: the boot window's gap
excluded (module docstring). -/
theorem il_write (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (hpd : s.pending = true)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z s.p + 1)
    (v0 v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v0 → restImg γr k0 C v1) (hW' : restImg γr k0 C v0 → restImg γr k0 C v1)
    (hng : bootWinOk v0 → C.dropLast = []) :
    srvRLogLb (GF := GF) γr.raft C ∗ srvPr γr k0 γls v0 ∗ ilLk γr k0 γls s ⊢
      |==> (srvPr γr k0 γls v1 ∗ ilLk γr k0 γls s ∗ monoNatLbOwn γls C.length) := by
  iintro ⟨#HC, Hpr, Hl⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, ⟨%hok, %h0⟩, #Hrows, #Hrp⟩
  icases monoNatAuthOwn_agree γls _ _ _ _ $$ Hn HnA with %hag
  have hnA := hag.2
  subst hnA
  iunfold ilReach at Hrp
  icases Hrp with ⟨%Bp, #HBp, %hBp⟩
  have lC : C.dropLast.length = C.length - 1 := List.length_dropLast
  unfold ixLinkOk at hok
  rcases hok with hl | ⟨-, hr⟩
  · -- the session's first raise: the prefix `A` ends in `[eff, p]`, as does `C.dropLast`
    ihave #HCd := srvRLogLb_mono γr.raft C.dropLast C (List.dropLast_prefix _) $$ HC
    ihave #Hrw := Hrows
    iunfold ilRows at Hrw
    ihave %hM := Hrw $$ %A %C.dropLast HA HCd
    have hM' := hM hl (by omega)
    have h1 : restImg γr k0 C.dropLast v0 := by
      rcases restImg_transfer hM' hrA with h | ⟨-, hb, hne⟩
      · exact h
      · exact absurd (hng hb) hne
    imod monoNat_halves_update γls A.length C.length (by omega) $$ Hn HnA with ⟨Hn, HnC, #Hlb⟩
    imodintro
    iframe Hlb
    isplitl [HnC]
    · iunfold srvPr
      iexists C
      iframe HC HnC
      ipureintro; exact hW h1
    iunfold ilLk
    iexists C.length
    iframe Hn Hrows
    isplitr
    · ipureintro; unfold ixLinkOk; exact ⟨.inr ⟨hpd, hC⟩, h0⟩
    iunfold ilReach
    iexists Bp
    iframe HBp
    ipureintro; exact hBp
  · -- a second update of the session: the prefix is already `C`
    icases srvRLogLb_eq_of_len γr A C (by omega) $$ [HA HC] with %hAC
    · iframe HA HC
    subst hAC
    ihave #Hlb := monoNatLbOwn_get γls _ A.length $$ Hn
    imodintro
    iframe Hlb
    isplitl [HnA]
    · iunfold srvPr
      iexists A
      iframe HA HnA
      ipureintro; exact hW' hrA
    iunfold ilLk
    iexists A.length
    iframe Hn Hrows
    isplitr
    · ipureintro; unfold ixLinkOk; exact ⟨.inr ⟨hpd, hC⟩, h0⟩
    iunfold ilReach
    iexists Bp
    iframe HBp
    ipureintro; exact hBp

/-- (`writes_doneR`: `k, p, eff := k`, not pending, under the lock) **The entry's writes closed**: the session raised
the counter to the entry's end (`monoNatLbOwn γls (k - ai0)`, `il_write`'s), so the link is in its pending arm, and it
holds at the closed state, with a committed prefix reaching `k`. -/
theorem il_done (γr : ReadNames) (k0 : Nat) (γls : GName) (s s' : ApplyState) (c : Nat)
    (hk : uint.Z s.k = uint.Z s.p + 1) (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k)
    (he' : s'.eff = s.k) (hp' : s'.p = s.k) :
    monoNatLbOwn (GF := GF) γls c ∗ ilReach γr (uint.Z s.k) ∗ ilLk γr k0 γls s ⊢ |==> ilLk γr k0 γls s' := by
  iintro ⟨#Hlb, #Hrk, Hl⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, ⟨%hok, %h0⟩, -, #Hrp⟩
  iunfold ilReach at Hrp
  icases Hrp with ⟨%Bp, -, %hBp⟩
  icases monoNatLbOwn_valid γls _ n c $$ Hn Hlb with %hcn'
  have hcn := hcn'.2
  imodintro
  iunfold ilLk
  iexists n
  iframe Hn
  rw [he', hp']
  iframe Hrk
  isplitr
  · ipureintro
    unfold ixLinkOk at hok ⊢
    rw [he', hp']
    refine ⟨.inl ?_, by omega⟩
    rcases hok with h | ⟨-, h⟩ <;> omega
  iapply ilRows_at

/-- (the timer's commit, `commit_save_auR`'s `commitOk`) **A commit storing `m ∈ [eff, p]`, nothing in flight, finds
the rest part of its certificate at `m`**: the committed prefix `B` ending at `m` has the lock side's view `v` as its
`restImg` (but for the boot window's gap). Nothing is spent. -/
theorem il_commit (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (m : w64) (hpd : s.pending = false)
    (hok : commitOk s m) (v : GMap GoString backend.BktData) :
    srvPr (GF := GF) γr k0 γls v ∗ ilLk γr k0 γls s ⊢
      srvPr γr k0 γls v ∗ ilLk γr k0 γls s ∗
        ∃ B : List EntryModel, srvRLogLb γr.raft B ∗
          ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ (restImg γr k0 B v ∨ (bootWinOk v ∧ B ≠ []))⌝ := by
  iintro ⟨Hpr, Hl⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, ⟨%hlk, %h0⟩, #Hrows, #Hrp⟩
  icases monoNatAuthOwn_agree γls _ _ _ _ $$ Hn HnA with %hag
  have hnA := hag.2
  subst hnA
  have hlk0 := hlk
  unfold ixLinkOk at hlk
  rw [hpd] at hlk
  have hl : uint.Z s.eff ≤ uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.raft.ai0 + A.length ≤ uint.Z s.p := by
    rcases hlk with h | ⟨h, -⟩
    · exact h
    · cases h
  unfold commitOk at hok
  iunfold ilReach at Hrp
  icases Hrp with ⟨%Bp, #HBp, %hBp⟩
  -- the prefix ending at `m`: `Bp`'s first `m - ai0` entries
  have e1 : (uint.nat m : Int) = uint.Z m := by simp [uint.nat]
  have e2 : (uint.nat γr.raft.ai0 : Int) = uint.Z γr.raft.ai0 := by simp [uint.nat]
  have hlen : ((Bp.take (uint.nat m - uint.nat γr.raft.ai0)).length : Int) = uint.Z m - uint.Z γr.raft.ai0 := by
    rw [List.length_take]; omega
  ihave #HB := srvRLogLb_mono γr.raft (Bp.take (uint.nat m - uint.nat γr.raft.ai0)) Bp (List.take_prefix _ _) $$ HBp
  ihave #Hrw := Hrows
  iunfold ilRows at Hrw
  ihave %hM := Hrw $$ %A %(Bp.take (uint.nat m - uint.nat γr.raft.ai0)) HA HB
  have hM' := hM hl (by omega)
  isplitl [HnA]
  · iunfold srvPr
    iexists A
    iframe HA HnA
    ipureintro; exact hrA
  isplitl [Hn]
  · iunfold ilLk
    iexists A.length
    iframe Hn Hrows
    isplitr
    · ipureintro; exact ⟨hlk0, h0⟩
    iunfold ilReach
    iexists Bp
    iframe HBp
    ipureintro; exact hBp
  iexists Bp.take (uint.nat m - uint.nat γr.raft.ai0)
  iframe HB
  ipureintro
  refine ⟨by omega, ?_⟩
  rcases restImg_transfer hM' hrA with h | ⟨-, hb, hne⟩
  · exact .inl h
  · exact .inr ⟨hb, hne⟩

/-! ### The interleaving: a skipped entry, the timer's commit, the next entry's write, the timer's commit -/

/-- **Step 0's interleaving** (v5, I-L): from the state `s0` (nothing in flight), the entry `i = p + 1` is processed
with no writes (`il_skip`, its identity row) and `ci := i` moves outside the lock (`il_k`); the batch timer commits,
storing `m = i` (`commitOk`: `eff ≤ i ≤ p`), and finds the rest part of its certificate at `i` (`il_commit`); the next
entry `j = i + 1` takes the lock (`il_hook`: `k := j`, pending), writes and raises the agreement to `C`'s end
(`il_write`), and closes (`il_done`: `k, p, eff := j`); the timer commits again, storing `j`, and finds its
certificate at `j` over the post-write view `v1`. Both certificates are the lock side's view as `restImg` of a committed
prefix ending at the stored index (but for the boot window's gap); the agreement is back at the closed state. -/
theorem il_noop_timer_write (γr : ReadNames) (k0 : Nat) (γls : GName) (s0 : ApplyState) (i j : w64)
    (hpd : s0.pending = false) (heff : uint.Z s0.eff ≤ uint.Z s0.p)
    (hi : uint.Z i = uint.Z s0.p + 1) (hj : uint.Z j = uint.Z i + 1)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z j)
    (v v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v → restImg γr k0 C v1) (hW' : restImg γr k0 C v → restImg γr k0 C v1)
    (hng : bootWinOk v → C.dropLast = []) :
    ilIdRow (GF := GF) γr k0 (uint.Z i) ∗ srvRLogLb γr.raft C ∗ srvPr γr k0 γls v ∗ ilLk γr k0 γls s0 ⊢
      |==> ((∃ B : List EntryModel, srvRLogLb γr.raft B ∗
              ⌜uint.Z i = uint.Z γr.raft.ai0 + B.length ∧ (restImg γr k0 B v ∨ (bootWinOk v ∧ B ≠ []))⌝) ∗
        (∃ B : List EntryModel, srvRLogLb γr.raft B ∗
              ⌜uint.Z j = uint.Z γr.raft.ai0 + B.length ∧ (restImg γr k0 B v1 ∨ (bootWinOk v1 ∧ B ≠ []))⌝) ∗
        srvPr γr k0 γls v1 ∗ ilLk γr k0 γls ⟨j, j, j, false⟩) := by
  iintro ⟨#Hid, #HC, Hpr, Hl⟩
  icases ilLk_ai0 γr k0 γls s0 $$ Hl with ⟨%h0, Hl⟩
  have lC : C.dropLast.length = C.length - 1 := List.length_dropLast
  ihave #HCd := srvRLogLb_mono γr.raft C.dropLast C (List.dropLast_prefix _) $$ HC
  ihave #Hri : ilReach γr (uint.Z i) $$ []
  · iunfold ilReach; iexists C.dropLast; iframe HCd; ipureintro; omega
  ihave #Hrj : ilReach γr (uint.Z j) $$ []
  · iunfold ilReach; iexists C; iframe HC; ipureintro; omega
  -- the skipped entry `i`, then `ci := i` outside the lock
  let s1 : ApplyState := { s0 with p := i }
  let s2 : ApplyState := { s1 with k := i }
  imod il_skip γr k0 γls s0 s1 i hpd hi rfl rfl hpd $$ [$Hid $Hri $Hl] with Hl
  ihave Hl := il_k γr k0 γls s1 s2 rfl rfl rfl $$ Hl
  -- the timer's commit at `i`
  icases il_commit γr k0 γls s2 i hpd ⟨by simp only [s2, s1]; omega, by simp only [s2, s1]; omega⟩ v $$ [$Hpr $Hl]
    with ⟨Hpr, Hl, Hc1⟩
  -- the entry `j`: the hook, the write, the close
  let s3 : ApplyState := { s2 with k := j, pending := true }
  ihave Hl := il_hook γr k0 γls s2 s3 hpd rfl rfl $$ Hl
  imod il_write γr k0 γls s3 rfl C (by simp only [s3, s2, s1]; omega) v v1 hW hW' hng $$ [$HC $Hpr $Hl]
    with ⟨Hpr, Hl, #Hlb⟩
  imod il_done γr k0 γls s3 ⟨j, j, j, false⟩ C.length (by simp only [s3, s2, s1]; omega)
    (by simp only [s3]; omega) rfl rfl $$ [$Hlb $Hrj $Hl] with Hl
  -- the timer's commit at `j`
  icases il_commit γr k0 γls ⟨j, j, j, false⟩ j rfl ⟨Int.le_refl _, Int.le_refl _⟩ v1 $$ [$Hpr $Hl]
    with ⟨Hpr, Hl, Hc2⟩
  imodintro
  iframe Hc1 Hc2 Hpr Hl

/-! ### The link's steps as the protocol's (`InvApply.lean`'s `lkStep`, `lkMoveK` at `ilTLink`) -/

theorem ilTLink_IL (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) :
    (ilTLink (GF := GF) γr k0 γls).IL s = ilLk γr k0 γls s := rfl

/-- `skip_doneR`'s step at `ilTLink`, with the skipped entry's identity row and a committed prefix reaching it. -/
theorem lkStep_il_skip (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (i : w64)
    (hp : s.pending = false) (hi : uint.Z i = uint.Z s.p + 1) :
    lkStep γ (ilTLink (GF := GF) γr k0 γls) (iprop(ilIdRow γr k0 (uint.Z i) ∗ ilReach γr (uint.Z i))) s
      { s with p := i } :=
  lkStep_of_IL γ _ _ s _ (by
    rw [ilTLink_IL, ilTLink_IL]
    iintro ⟨⟨#Hid, #Hr⟩, Hl⟩
    iapply il_skip γr k0 γls s { s with p := i } i hp hi rfl rfl hp $$ [$Hid $Hr $Hl])

/-- `ci_advance_au`/`wp_ci_get`'s move at `ilTLink`: the link does not read the consistent index. -/
theorem lkMoveK_il (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γls : GName) :
    lkMoveK γ (ilTLink (GF := GF) γr k0 γls) iprop(True) :=
  lkMoveK_of_IL γ _ (fun s k => by rw [ilTLink_IL, ilTLink_IL]; exact il_k γr k0 γls s _ rfl rfl rfl)

/-- `hook_set_auR`'s step at `ilTLink`. -/
theorem lkStep_il_hook (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState)
    (i : w64) (hp : s.pending = false) :
    lkStep γ (ilTLink (GF := GF) γr k0 γls) iprop(True) s { s with k := i, pending := true } :=
  lkStep_of_IL γ _ _ s _ (by
    rw [ilTLink_IL, ilTLink_IL]
    iintro ⟨-, Hl⟩
    imodintro
    iapply il_hook γr k0 γls s { s with k := i, pending := true } hp rfl rfl $$ Hl)

/-- `writes_doneR`'s step at `ilTLink`: the session raised the counter to the entry's end (`il_write`'s lower bound)
and a committed prefix reaches it. -/
theorem lkStep_il_done (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (c : Nat)
    (hk : uint.Z s.k = uint.Z s.p + 1) (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k) :
    lkStep γ (ilTLink (GF := GF) γr k0 γls) (iprop(monoNatLbOwn γls c ∗ ilReach γr (uint.Z s.k))) s
      { k := s.k, p := s.k, eff := s.k, pending := false } :=
  lkStep_of_IL γ _ _ s _ (by
    rw [ilTLink_IL, ilTLink_IL]
    iintro ⟨⟨#Hlb, #Hr⟩, Hl⟩
    iapply il_done γr k0 γls s _ c hk hc rfl rfl $$ [$Hlb $Hr $Hl])

end defs

end EtcdGrove
end Perennial
