/- Lean-first (no Rocq counterpart).

**I-L's agreement between the apply protocol and the batch lock: step 0** (v5, "Server and serving proofs", I-L;
`notes/crash-dev/design.md` §2, "I-L, restated per session"). The batch lock's side is the server's `Pr`, `srvPr γr k0
γls v` (`SrvPr.lean`): the lock side's rest view `v` is `restImg` of a committed prefix `A`, with the lock's half of the
counter `γls` at `|A|`. This module is the apply protocol's side, `ilLk γr k0 γls s` at the protocol's state `s`
(`InvApply.lean`'s `ApplyState`): the counter's other half at `n`, with one bound in every phase (`ilBound`:
`ai0 ≤ eff ≤ ai0 + n ≤ p + (1 if an entry's writes are in flight)`; the KV mirror's `ixLinkOk` with `ai0 ≤ eff`, at
`eff ≤ p`, `ilBound_iff_ixLinkOk`), the **identity rows** of `(eff,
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

**The boot window never transfers** (lead 1's finding 1; ledger 2026-12-12, "I-L finding 1", approved):
`restImg`'s second arm (the first start's boot window) holds at the empty prefix only, so it does not move along an
identity row to a longer prefix. Its arm is at stored index `0` (`γr.kv.c0 = 0`, the boot window's commits store `0`),
where Go and the model have no identity row past the empty prefix: the first committed entry is the boot log's first
`ConfChangeAddNode`, which `ValidateConfigurationChange` accepts against the empty `members` bucket
(`server/etcdserver/api/membership/cluster.go:306-346` at the pin) and which writes it (`restModelAt_first_bk_ne`,
`ilFirst`; `ilRows_first`, `ilRows_gap`). So `il_commit` and `il_write` transfer `restImg` with no exception, from the
server's raft-log invariant (`srvRaftLogInv`, persistent).

Defs tier: definitions and lemmas over ghost state, no proof of a Go function. Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- (I-L) **The image model the rest buckets are written in**, of a committed prefix `A`: the lease table and the rest
model's buckets of `pre ++ A` from the start window `k0`, and the auth state after `A`. `restImg`'s image arm reads nothing
else (`restImgI_congr`). Only the buckets of the rest model (`RestM.bk`), not its in-memory members (`RestM.mem`): a conf
entry processed with no backend write changes the members (Go's `applyConfChange` at `shouldApplyV3 = false`), so an
identity row over the whole `RestM` could be refuted (ledger 2026-12-12, "I-L step 2, the fold: design as found"). -/
def ilModel (γr : ReadNames) (k0 : Nat) (A : List EntryModel) :
    LeaseTable × GMap GoString backend.BktData × auth.AuthState :=
  (kvLeases γr.kv (γr.raft.pre ++ A), (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk,
    (srvImgModelOn γr A).2.2.2.2)

/-- A lease record's put changes the buckets as a function of the buckets. -/
theorem restGrantT_bk_congr (id t : w64) (r1 r2 : apply.RestM) (h : r1.bk = r2.bk) :
    (apply.restGrantT id t r1).bk = (apply.restGrantT id t r2).bk := by
  unfold apply.restGrantT apply.RestM.putIn
  simp only [h]

/-- The leased rest image's buckets are a function of the buckets. -/
theorem restLeasesWith_bk_congrIL (f : w64 → w64) (ids : List w64) (r1 r2 : apply.RestM) (h : r1.bk = r2.bk) :
    (apply.restLeasesWith f ids r1).bk = (apply.restLeasesWith f ids r2).bk := by
  unfold apply.restLeasesWith
  induction ids generalizing r1 r2 with
  | nil => exact h
  | cons id ids ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (restGrantT_bk_congr id (f id) r1 r2 h)

/-- (I-L) **`restImg`'s image arm**: the rest buckets but the auth ones as the rest model of `pre ++ A` from `k0`, with
the lease records at some TTLs, and the auth buckets at the auth state after `A`. -/
def restImgI (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (v : GMap GoString backend.BktData) : Prop :=
  bkRestAtNALk γr.kv.lt.mt (kvLeases γr.kv (γr.raft.pre ++ A)) γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A) v ∧
    authBucketsAt (srvImgModelOn γr A).2.2.2.2 v

theorem restImg_iff (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (v : GMap GoString backend.BktData) :
    restImg γr k0 A v ↔ restImgI γr k0 A v ∨ (A = [] ∧ γr.raft.pre = [] ∧ γr.kv.c0 = W64 0 ∧ bootWinOk v) :=
  Iff.rfl

/-- The image arm reads only `ilModel`. -/
theorem restImgI_congr {γr : ReadNames} {k0 : Nat} {A B : List EntryModel} {v : GMap GoString backend.BktData}
    (h : ilModel γr k0 A = ilModel γr k0 B) (hA : restImgI γr k0 A v) : restImgI γr k0 B v := by
  unfold ilModel at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold restImgI bkRestAtNALk at *
  obtain ⟨⟨f, hf, hD⟩, ha⟩ := hA
  refine ⟨⟨f, h1 ▸ hf, fun n hn hna => ?_⟩, h3 ▸ ha⟩
  rw [hD n hn hna, ← h1, restLeasesWith_bk_congrIL f _ _ _ h2]

/-- **`restImg` moves along `ilModel`**, given that at stored index `0` nothing moves the empty prefix (`hgap`, what
`ilRows_gap` gives: the boot window's arm stays at the empty prefix). -/
theorem restImg_transfer {γr : ReadNames} {k0 : Nat} {A B : List EntryModel} {v : GMap GoString backend.BktData}
    (h : ilModel γr k0 A = ilModel γr k0 B) (hgap : A = [] → γr.kv.c0 = W64 0 → B = [])
    (hA : restImg γr k0 A v) : restImg γr k0 B v := by
  rcases hA with hI | ⟨h0, hpre, hc0, hb⟩
  · exact .inl (restImgI_congr h hI)
  · exact .inr ⟨hgap h0 hc0, hpre, hc0, hb⟩

end pure

section first
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-! ### Finding 1: the boot log's first entry writes -/

/-- A conf entry's step changes the buckets as a function of the buckets. -/
theorem restEntry_bk_congr_conf (c0 : w64) (m : EntryModel) (hm : m.typ ≠ W32 0) (r1 r2 : apply.RestM)
    (h : r1.bk = r2.bk) : (restEntry c0 m r1).bk = (restEntry c0 m r2).bk := by
  unfold restEntry
  simp only [hm, ↓reduceIte]
  cases ccDecodeV1 m.data with
  | none => exact h
  | some cc => exact ccRest_bk_congr _ cc r1 r2 h

/-- (I-L, finding 1) **The boot log's first entry writes the `members` bucket**, whatever the start window `k`: at a
start with stored index `0` it is applied with `v3` (its index `1` is above `0`), and it is an `AddNode` that
validates against the empty `members` bucket of the first start's buckets (`boot_step` from `bootInv_start`), so it
puts its member there (Go: `applyConfChange`'s `ValidateConfigurationChange` reads the `members` bucket,
`server/etcdserver/api/membership/cluster.go:306-346`, and `AddMember` writes it, at the pin). -/
theorem restModelAt_first_bk_ne (ps : List w64) (b : List EntryM) (k : Nat) (e : EntryM)
    (hps : srvBootLogOk ps b)
    (hbcc : ∀ e ∈ b, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (he : b[0]? = some e) :
    (restModelAt (W64 0) b k [EntryModel.ofM e]).bk ≠ (restModelAt (W64 0) b k []).bk := by
  obtain ⟨-, -, hk⟩ := hps
  obtain ⟨-, hix, hty, cc, hd, -, -⟩ := hk 0 e he
  have hok := hbcc e (List.mem_of_getElem? he) cc hd
  have hst := boot_step ps [] e ⟨restBootBk, ∅⟩ (bootInv_start ps) hty (by rw [hix]; omega) cc hd hok
    (by simp [bootSaved]) (by simp [bootSaved]) (by simp [bootSaved]) (by simp [bootSaved])
  have htyne : (EntryModel.ofM e).typ ≠ W32 0 := by simp only [EntryModel.ofM, hty]; decide
  have h1 : (restModelAt (W64 0) b k [EntryModel.ofM e]).bk =
      (restEntry (W64 0) (EntryModel.ofM e) ⟨restBootBk, ∅⟩).bk :=
    restEntry_bk_congr_conf _ _ htyne _ _ rfl
  have h2 : (restModelAt (W64 0) b k []).bk = restBootBk := rfl
  rw [h1, h2]
  intro heq
  obtain ⟨-, hb, -⟩ := hst
  have hin : membership.ccMemberAt cc ∈ bootSaved ([] ++ [e]) := by simp [bootSaved, hd]
  have hl := (hb (apply.memberKey (membership.ccMemberAt cc).id)
    (apply.memberEnc (membership.ccMemberAt cc))).2 ⟨_, hin, rfl, rfl⟩
  rw [heq] at hl
  simp [memBktOf, restBootBk, GMap.lookup_insert_eq_iff] at hl

end first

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

/-- (I-L) **The link's bound, one fact in every phase**: the log's start `ai0`, then `eff`, then the counter's prefix
end `e`, then `p`, or one past `p` while an entry's writes are in flight (`pending`: its writer raises the counter to the
entry's end before the close moves `p`). -/
def ilBound (ai0 : Int) (s : ApplyState) (e : Int) : Prop :=
  ai0 ≤ uint.Z s.eff ∧ uint.Z s.eff ≤ e ∧ e ≤ uint.Z s.p + (if s.pending then 1 else 0)

/-- With nothing in flight, the bound puts `e` in `[eff, p]`. -/
theorem ilBound_closed {ai0 : Int} {s : ApplyState} {e : Int} (hp : s.pending = false) :
    ilBound ai0 s e ↔ ai0 ≤ uint.Z s.eff ∧ uint.Z s.eff ≤ e ∧ e ≤ uint.Z s.p := by
  simp [ilBound, hp]

/-- With an entry's writes in flight, the bound puts `e` in `[eff, p + 1]`. -/
theorem ilBound_pending {ai0 : Int} {s : ApplyState} {e : Int} (hp : s.pending = true) :
    ilBound ai0 s e ↔ ai0 ≤ uint.Z s.eff ∧ uint.Z s.eff ≤ e ∧ e ≤ uint.Z s.p + 1 := by
  simp [ilBound, hp]

/-- The bound is the KV mirror's `ixLinkOk` and `ai0 ≤ eff`, at a state with `eff ≤ p`. -/
theorem ilBound_iff_ixLinkOk {ai0 : Int} {s : ApplyState} {e : Int} (h : uint.Z s.eff ≤ uint.Z s.p) :
    ilBound ai0 s e ↔ ixLinkOk s e ∧ ai0 ≤ uint.Z s.eff := by
  unfold ilBound ixLinkOk
  cases hp : s.pending <;> simp only [Bool.false_eq_true, ite_false, ite_true, false_and, or_false, true_and] <;> omega

/-- (I-L) **The apply protocol's side of the agreement** at its state `s`: the counter `γls`'s other half (`srvPr`
holds one) at `n`, whose prefix end `ai0 + n` is within the link's bound (`ilBound`), the identity rows of `(eff, p]`
and a committed prefix reaching `p`. -/
def ilLk (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) : IProp GF :=
  iprop(∃ n : Nat, monoNatAuthOwn γls (1 : Qp).half n ∗
    ⌜ilBound (uint.Z γr.raft.ai0) s (uint.Z γr.raft.ai0 + n)⌝ ∗
    ilRows γr k0 (uint.Z s.eff) (uint.Z s.p) ∗ ilReach γr (uint.Z s.p))

instance ilLk_timeless (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) :
    Timeless (ilLk (GF := GF) γr k0 γls s) := by
  unfold ilLk; infer_instance

/-- (I-L) **The agreement as the apply protocol's link** (`consInv γ Rw (ilTLink …)`): the live part `ilLk` at the
current backend's counter `π.ls`; the boot part is `consLk`'s own (the current backend's counter at its opened stored
index, `lsOwn`) and the half of the install flag `γb` at `false`. (I-L, lead 10, ledger 2026-12-12 "the boot disjunct
at the stored index") The flag's discarded `true` (the live part installed) is what a step that processes an entry
holds, which refutes the boot part (`lkStep_of_IL`'s `hB`), as the server's published slot refutes `srvLink`'s. -/
def ilTLink (γr : ReadNames) (k0 : Nat) (γb : GName) : TLink GF :=
  ⟨dghostVar γb (DFrac.own (1 : Qp).half) false, fun π => ilLk γr k0 π.ls, by infer_instance,
   fun _ _ => by infer_instance⟩

/-- The install flag's `true` refutes `ilTLink`'s boot part. -/
theorem ilTLink_B_installed (γr : ReadNames) (k0 : Nat) (γb : GName) :
    dghostVar (GF := GF) γb DFrac.discard true ∗ (ilTLink (GF := GF) γr k0 γb).B ⊢ False := by
  show dghostVar (GF := GF) γb DFrac.discard true ∗ dghostVar γb (DFrac.own (1 : Qp).half) false ⊢ False
  iintro ⟨H1, H2⟩
  icases dghostVar_agree γb true _ false _ $$ H1 H2 with %H
  exact absurd H (by decide)

/-- The link's log start is not above `eff`. -/
theorem ilLk_ai0 (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) :
    ilLk (GF := GF) γr k0 γls s ⊢ ⌜uint.Z γr.raft.ai0 ≤ uint.Z s.eff⌝ ∗ ilLk γr k0 γls s := by
  iintro Hl
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, %hok, #Hrows, #Hrp⟩
  isplitr
  · ipureintro; exact hok.1
  iunfold ilLk
  iexists n
  iframe Hn Hrows Hrp
  ipureintro; exact hok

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

/-- (I-L, finding 1) **At a start with stored index `0`, the committed log's first entry is no identity row of
`ilModel`**: it is the boot log's first entry (`srvRaftLogInv`: nothing before the start, the boot log committed
first), which writes the `members` bucket (`restModelAt_first_bk_ne`). -/
theorem ilFirst (γr : ReadNames) (k0 : Nat) (B : List EntryModel) (hc0 : γr.kv.c0 = W64 0) (hB : B ≠ []) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft B ⊢
      ⌜ilModel γr k0 (B.take 1) ≠ ilModel γr k0 []⌝ := by
  unfold srvRaftLogInv
  iintro ⟨⟨-, #Hcl, -, -, %hpre, #Hb, %Hok⟩, #HL⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, -, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γr.raft (γr.raft.raft.boot.map EntryModel.ofM) B $$ [Hb HL]
  · iframe Hb HL
  ipureintro
  obtain ⟨hvs, -, hps, -⟩ := Hok
  have hlen := hps.1
  have hpos : 0 < γr.raft.raft.boot.length := by
    rw [hlen]; cases h : γr.raft.raft.vs with
    | nil => exact absurd h hvs
    | cons _ _ => simp
  obtain ⟨e, he⟩ : ∃ e, γr.raft.raft.boot[0]? = some e := ⟨_, List.getElem?_eq_getElem hpos⟩
  have hhead : (γr.raft.raft.boot.map EntryModel.ofM).head? = some (EntryModel.ofM e) := by
    rw [List.head?_map, List.head?_eq_getElem?, he]; rfl
  obtain ⟨x, B', rfl⟩ : ∃ x B', B = x :: B' := by
    cases B with
    | nil => exact absurd rfl hB
    | cons x B' => exact ⟨x, B', rfl⟩
  have hx : x = EntryModel.ofM e := by
    have hm : (x :: B').head? = some x := rfl
    rcases Hp with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [← ht, List.head?_append, hhead] at hm
      simpa using hm.symm
    · rw [← ht, List.head?_append, hm] at hhead
      simpa using hhead
  subst hx
  have hbcc : ∀ e ∈ γr.raft.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γr.raft.raft.vs) cc := fun e he cc hd => Hbcc0 e he cc hd
  have hne := restModelAt_first_bk_ne γr.raft.raft.vs γr.raft.raft.boot k0 e hps hbcc he
  intro heq
  apply hne
  unfold ilModel at heq
  simp only [Prod.mk.injEq] at heq
  have h2 := heq.2.1
  rw [hpre, hc0] at h2
  simp only [List.take_succ_cons, List.take_zero, List.nil_append] at h2
  rw [h2]

/-- (I-L, finding 1) **No identity rows across the first entry at a start with stored index `0`**: rows of `(eff, p]`
holding the empty prefix (`eff ≤ ai0`) reach no committed prefix past it. What closes `restImg_transfer`'s gap, whose
boot-window arm is at stored index `0` (the boot window's commits store `0`). -/
theorem ilRows_first (γr : ReadNames) (k0 : Nat) (eff p : Int) (B : List EntryModel) (hc0 : γr.kv.c0 = W64 0)
    (heff : eff ≤ uint.Z γr.raft.ai0) (hB : uint.Z γr.raft.ai0 + B.length ≤ p) :
    srvRaftLogInv (GF := GF) γr.raft ∗ ilRows γr k0 eff p ∗ srvRLogLb γr.raft [] ∗ srvRLogLb γr.raft B ⊢
      ⌜B = []⌝ := by
  iintro ⟨#Hinv, #Hr, #H0, #HB⟩
  by_cases hne : B = []
  · ipureintro; exact hne
  ihave #HB1 := srvRLogLb_mono γr.raft (B.take 1) B (List.take_prefix _ _) $$ HB
  ihave %hf := ilFirst γr k0 B hc0 hne $$ [Hinv HB]
  · iframe Hinv HB
  iunfold ilRows at Hr
  ihave %hM := Hr $$ %([] : List EntryModel) %(B.take 1) H0 HB1
  have hl : (B.take 1).length = 1 := by
    rw [List.length_take]; have : B.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h); omega
  exact absurd (hM (by simp; omega) (by simp; omega)).symm hf

/-- (I-L, finding 1) **`restImg_transfer`'s premise from the rows**: two committed prefixes ending in `[eff, p]`, the
first empty at stored index `0`, are both empty. -/
theorem ilRows_gap (γr : ReadNames) (k0 : Nat) (eff p : Int) (A B : List EntryModel)
    (hA : eff ≤ uint.Z γr.raft.ai0 + A.length) (hB : uint.Z γr.raft.ai0 + B.length ≤ p) :
    srvRaftLogInv (GF := GF) γr.raft ∗ ilRows γr k0 eff p ∗ srvRLogLb γr.raft A ∗ srvRLogLb γr.raft B ⊢
      ⌜A = [] → γr.kv.c0 = W64 0 → B = []⌝ := by
  by_cases h : A = [] ∧ γr.kv.c0 = W64 0
  · obtain ⟨rfl, hc0⟩ := h
    iintro ⟨#Hi, #Hr, #HA, #HB⟩
    ihave %hB0 := ilRows_first γr k0 eff p B hc0 (by simpa using hA) hB $$ [Hi Hr HA HB]
    · iframe Hi Hr HA HB
    ipureintro; intro _ _; exact hB0
  · iintro -
    ipureintro; intro h1 h2; exact absurd ⟨h1, h2⟩ h

/-! ### The link's steps (one per step of the apply protocol) -/

/-- (`skip_doneR`) **An entry processed with no writes** (`p := i = p + 1`, not pending): its identity row and a
committed prefix reaching it keep the link. -/
theorem il_skip (γr : ReadNames) (k0 : Nat) (γls : GName) (s s' : ApplyState) (i : w64)
    (hp : s.pending = false) (hi : uint.Z i = uint.Z s.p + 1)
    (he' : s'.eff = s.eff) (hp' : s'.p = i) (hpd' : s'.pending = false) :
    ilIdRow (GF := GF) γr k0 (uint.Z i) ∗ ilReach γr (uint.Z i) ∗ ilLk γr k0 γls s ⊢ |==> ilLk γr k0 γls s' := by
  iintro ⟨#Hid, #Hri, Hl⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, %hok, #Hrows, #Hrp⟩
  rw [ilBound_closed hp] at hok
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
  rw [ilBound_closed hpd', he', hp']
  omega

/-- (`ci_advance_au`, `wp_ci_get`, any change of `ci` alone) **The link does not read the consistent index.** -/
theorem il_k (γr : ReadNames) (k0 : Nat) (γls : GName) (s s' : ApplyState)
    (he' : s'.eff = s.eff) (hp' : s'.p = s.p) (hpd' : s'.pending = s.pending) :
    ilLk (GF := GF) γr k0 γls s ⊢ ilLk γr k0 γls s' := by
  unfold ilLk ilBound
  rw [he', hp', hpd']

/-- (`hook_set_auR`) **The post-lock hook** (`k := p + 1`, pending): the link's prefix stays in `[eff, p]`. -/
theorem il_hook (γr : ReadNames) (k0 : Nat) (γls : GName) (s s' : ApplyState) (hp : s.pending = false)
    (he' : s'.eff = s.eff) (hp' : s'.p = s.p) :
    ilLk (GF := GF) γr k0 γls s ⊢ ilLk γr k0 γls s' := by
  iintro Hl
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, %hok, #Hrows, #Hrp⟩
  iunfold ilLk
  iexists n
  iframe Hn
  rw [he', hp']
  iframe Hrows Hrp
  ipureintro
  rw [ilBound_closed hp] at hok
  unfold ilBound
  rw [he', hp']
  split <;> omega

/-- (the writer's update at `Unlock`, inside the entry's session: pending, `k = p + 1`) **An entry's writes raise the
agreement to the entry's end**: from the lock side's `srvPr` at the session-start view `v0` and the link, with the
committed prefix `C` reaching the entry (`ai0 + |C| = p + 1`) and the writer's law (`hW`: the view `v1` is `v0` with
the entry's rest writes; `hW'`: a second update of the same session), the lock side's `srvPr` at `v1` with the counter
at `|C|` (both halves), and the link at the same state, now in its pending arm (`p + 1`). -/
theorem il_write (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (hpd : s.pending = true)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z s.p + 1)
    (v0 v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v0 → restImg γr k0 C v1) (hW' : restImg γr k0 C v0 → restImg γr k0 C v1) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft C ∗ srvPr γr k0 γls v0 ∗ ilLk γr k0 γls s ⊢
      |==> (srvPr γr k0 γls v1 ∗ ilLk γr k0 γls s ∗ monoNatLbOwn γls C.length) := by
  iintro ⟨#Hinv, #HC, Hpr, Hl⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, %hok, #Hrows, #Hrp⟩
  icases monoNatAuthOwn_agree γls _ _ _ _ $$ Hn HnA with %hag
  have hnA := hag.2
  subst hnA
  iunfold ilReach at Hrp
  icases Hrp with ⟨%Bp, #HBp, %hBp⟩
  have lC : C.dropLast.length = C.length - 1 := List.length_dropLast
  rw [ilBound_pending hpd] at hok
  by_cases hfirst : uint.Z γr.raft.ai0 + A.length ≤ uint.Z s.p
  · -- the session's first raise: the prefix `A` ends in `[eff, p]`, as does `C.dropLast`
    have hl : uint.Z s.eff ≤ uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.raft.ai0 + A.length ≤ uint.Z s.p :=
      ⟨hok.2.1, hfirst⟩
    ihave #HCd := srvRLogLb_mono γr.raft C.dropLast C (List.dropLast_prefix _) $$ HC
    ihave #Hrw := Hrows
    iunfold ilRows at Hrw
    ihave %hM := Hrw $$ %A %C.dropLast HA HCd
    have hM' := hM hl (by omega)
    ihave %hgap := ilRows_gap γr k0 (uint.Z s.eff) (uint.Z s.p) A C.dropLast hl.1 (by omega) $$
      [Hinv Hrows HA HCd]
    · iframe Hinv Hrows HA HCd
    have h1 : restImg γr k0 C.dropLast v0 := restImg_transfer hM' hgap hrA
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
    · ipureintro; rw [ilBound_pending hpd]; omega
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
    · ipureintro; rw [ilBound_pending hpd]; omega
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
  icases Hl with ⟨%n, Hn, %hok, -, #Hrp⟩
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
    unfold ilBound at hok ⊢
    rw [he', hp']
    have hpd : uint.Z γr.raft.ai0 + n ≤ uint.Z s.p + 1 := by split at hok <;> omega
    split <;> omega
  iapply ilRows_at

/-- (the timer's commit, `commit_save_auR`'s `commitOk`) **A commit storing `m ∈ [eff, p]`, nothing in flight, finds
the rest part of its certificate at `m`**: the committed prefix `B` ending at `m` has the lock side's view `v` as its
`restImg`. Nothing is spent. -/
theorem il_commit (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (m : w64) (hpd : s.pending = false)
    (hok : commitOk s m) (v : GMap GoString backend.BktData) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvPr γr k0 γls v ∗ ilLk γr k0 γls s ⊢
      srvPr γr k0 γls v ∗ ilLk γr k0 γls s ∗
        ∃ B : List EntryModel, srvRLogLb γr.raft B ∗ ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝ := by
  iintro ⟨#Hinv, Hpr, Hl⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A, #HA, HnA, %hrA⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, %hlk, #Hrows, #Hrp⟩
  icases monoNatAuthOwn_agree γls _ _ _ _ $$ Hn HnA with %hag
  have hnA := hag.2
  subst hnA
  have hlk0 := hlk
  rw [ilBound_closed hpd] at hlk
  have hl : uint.Z s.eff ≤ uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.raft.ai0 + A.length ≤ uint.Z s.p :=
    hlk.2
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
  ihave %hgap := ilRows_gap γr k0 (uint.Z s.eff) (uint.Z s.p) A (Bp.take (uint.nat m - uint.nat γr.raft.ai0)) hl.1
    (by omega) $$ [Hinv Hrows HA HB]
  · iframe Hinv Hrows HA HB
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
    · ipureintro; exact hlk0
    iunfold ilReach
    iexists Bp
    iframe HBp
    ipureintro; exact hBp
  iexists Bp.take (uint.nat m - uint.nat γr.raft.ai0)
  iframe HB
  ipureintro
  exact ⟨by omega, restImg_transfer hM' hgap hrA⟩

/-! ### The interleaving: a skipped entry, the timer's commit, the next entry's write, the timer's commit -/

/-- **Step 0's interleaving** (v5, I-L): from the state `s0` (nothing in flight), the entry `i = p + 1` is processed
with no writes (`il_skip`, its identity row) and `ci := i` moves outside the lock (`il_k`); the batch timer commits,
storing `m = i` (`commitOk`: `eff ≤ i ≤ p`), and finds the rest part of its certificate at `i` (`il_commit`); the next
entry `j = i + 1` takes the lock (`il_hook`: `k := j`, pending), writes and raises the agreement to `C`'s end
(`il_write`), and closes (`il_done`: `k, p, eff := j`); the timer commits again, storing `j`, and finds its
certificate at `j` over the post-write view `v1`. Both certificates are the lock side's view as `restImg` of a committed
prefix ending at the stored index; the agreement is back at the closed state. -/
theorem il_noop_timer_write (γr : ReadNames) (k0 : Nat) (γls : GName) (s0 : ApplyState) (i j : w64)
    (hpd : s0.pending = false) (heff : uint.Z s0.eff ≤ uint.Z s0.p)
    (hi : uint.Z i = uint.Z s0.p + 1) (hj : uint.Z j = uint.Z i + 1)
    (C : List EntryModel) (hC : uint.Z γr.raft.ai0 + C.length = uint.Z j)
    (v v1 : GMap GoString backend.BktData)
    (hW : restImg γr k0 C.dropLast v → restImg γr k0 C v1) (hW' : restImg γr k0 C v → restImg γr k0 C v1) :
    srvRaftLogInv (GF := GF) γr.raft ∗ ilIdRow γr k0 (uint.Z i) ∗ srvRLogLb γr.raft C ∗ srvPr γr k0 γls v ∗
        ilLk γr k0 γls s0 ⊢
      |==> ((∃ B : List EntryModel, srvRLogLb γr.raft B ∗
              ⌜uint.Z i = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝) ∗
        (∃ B : List EntryModel, srvRLogLb γr.raft B ∗
              ⌜uint.Z j = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v1⌝) ∗
        srvPr γr k0 γls v1 ∗ ilLk γr k0 γls ⟨j, j, j, false⟩) := by
  iintro ⟨#Hinv, #Hid, #HC, Hpr, Hl⟩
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
  icases il_commit γr k0 γls s2 i hpd ⟨by simp only [s2, s1]; omega, by simp only [s2, s1]; omega⟩ v $$ [$Hinv $Hpr $Hl]
    with ⟨Hpr, Hl, Hc1⟩
  -- the entry `j`: the hook, the write, the close
  let s3 : ApplyState := { s2 with k := j, pending := true }
  ihave Hl := il_hook γr k0 γls s2 s3 hpd rfl rfl $$ Hl
  imod il_write γr k0 γls s3 rfl C (by simp only [s3, s2, s1]; omega) v v1 hW hW' $$ [$Hinv $HC $Hpr $Hl]
    with ⟨Hpr, Hl, #Hlb⟩
  imod il_done γr k0 γls s3 ⟨j, j, j, false⟩ C.length (by simp only [s3, s2, s1]; omega)
    (by simp only [s3]; omega) rfl rfl $$ [$Hlb $Hrj $Hl] with Hl
  -- the timer's commit at `j`
  icases il_commit γr k0 γls ⟨j, j, j, false⟩ j rfl ⟨Int.le_refl _, Int.le_refl _⟩ v1 $$ [$Hinv $Hpr $Hl]
    with ⟨Hpr, Hl, Hc2⟩
  imodintro
  iframe Hc1 Hc2 Hpr Hl

/-! ### The link's steps as the protocol's (`InvApply.lean`'s `lkStep`, `lkMoveK` at `ilTLink`) -/

theorem ilTLink_IL (γr : ReadNames) (k0 : Nat) (γb : GName) (π : ApplyPhys) (s : ApplyState) :
    (ilTLink (GF := GF) γr k0 γb).IL π s = ilLk γr k0 π.ls s := rfl

/-- `skip_doneR`'s step at `ilTLink`, with the skipped entry's identity row and a committed prefix reaching it, and the
installed flag (the boot part refuted). -/
theorem lkStep_il_skip (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb : GName) (s : ApplyState) (i : w64)
    (hp : s.pending = false) (hi : uint.Z i = uint.Z s.p + 1) :
    lkStep γ (ilTLink (GF := GF) γr k0 γb)
      (iprop(dghostVar γb DFrac.discard true ∗ ilIdRow γr k0 (uint.Z i) ∗ ilReach γr (uint.Z i))) s
      { s with p := i } :=
  lkStep_of_IL γ _ _ s _ (Or.inr (by
    iintro ⟨⟨#Hb, -⟩, HB⟩; iapply ilTLink_B_installed γr k0 γb $$ [$Hb $HB])) (by
    rw [ilTLink_IL, ilTLink_IL]
    iintro ⟨⟨-, #Hid, #Hr⟩, Hl⟩
    iapply il_skip γr k0 γ.ph.ls s { s with p := i } i hp hi rfl rfl hp $$ [$Hid $Hr $Hl])

/-- `ci_advance_au`/`wp_ci_get`'s move at `ilTLink`: the link does not read the consistent index. -/
theorem lkMoveK_il (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb : GName) :
    lkMoveK γ (ilTLink (GF := GF) γr k0 γb) iprop(True) :=
  lkMoveK_of_IL γ _ (fun π s k => by rw [ilTLink_IL, ilTLink_IL]; exact il_k γr k0 π.ls s _ rfl rfl rfl)

/-- `hook_set_auR`'s step at `ilTLink`. -/
theorem lkStep_il_hook (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb : GName) (s : ApplyState)
    (i : w64) (hp : s.pending = false) :
    lkStep γ (ilTLink (GF := GF) γr k0 γb) iprop(True) s { s with k := i, pending := true } :=
  lkStep_of_IL γ _ _ s _ (Or.inl rfl) (by
    rw [ilTLink_IL, ilTLink_IL]
    iintro ⟨-, Hl⟩
    imodintro
    iapply il_hook γr k0 γ.ph.ls s { s with k := i, pending := true } hp rfl rfl $$ Hl)

/-- `writes_doneR`'s step at `ilTLink`: the session raised the counter to the entry's end (`il_write`'s lower bound)
and a committed prefix reaches it, and the installed flag (the boot part refuted). -/
theorem lkStep_il_done (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb : GName) (s : ApplyState) (c : Nat)
    (hk : uint.Z s.k = uint.Z s.p + 1) (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k) :
    lkStep γ (ilTLink (GF := GF) γr k0 γb)
      (iprop(dghostVar γb DFrac.discard true ∗ monoNatLbOwn γ.ph.ls c ∗ ilReach γr (uint.Z s.k))) s
      { k := s.k, p := s.k, eff := s.k, pending := false } :=
  lkStep_of_IL γ _ _ s _ (Or.inr (by
    iintro ⟨⟨#Hb, -⟩, HB⟩; iapply ilTLink_B_installed γr k0 γb $$ [$Hb $HB])) (by
    rw [ilTLink_IL, ilTLink_IL]
    iintro ⟨⟨-, #Hlb, #Hr⟩, Hl⟩
    iapply il_done γr k0 γ.ph.ls s _ c hk hc rfl rfl $$ [$Hlb $Hr $Hl])

end defs

end EtcdGrove
end Perennial
