/- Lean-first (no Rocq counterpart).

**I-L step 0, part 2: the metaSnap committed hook-key read, route (i), with a timer session open** (v5, "Server and
serving proofs", "metaSnap is an open-time read law"; `/shared/tmp/zeldovich-proving-3/m1left/metaSnap.md` §3, §5).
A prototype of both ends of `bootstrapBackend.metaSnap.law`'s discharge, at the ghost and model level; nothing imports
it and no statement moves.

**One invariant** (LEAD-RULES "Invariant first"). A ghost variable `γc` holds the backend's *committed* meta pair `mc`
(the consistent index and term keys of bbolt's committed data `C`). Its two halves have fixed owners:

- the backend's invariant (producer end) holds one half, with `metaIs st.C mc` and `hkRd P st` (the readers' view of the
  hook's own keys is `C`'s); only a commit changes `C`, and only there does the half move (`hkC_commit`);
- the apply protocol's invariant (consumer end) holds the other, with the single fact `metaWinOk γ s mc`: **at a boot
  window state the committed pair is the opened one**, `bootWinSt γ s → mc = γ.m0`. It holds in every phase; no arm.

Readers (`ReadTx` under `RLock`, and the unlocked `UnsafeConsistentIndex` under the batch lock) read the committed view:
the read rule's linearization point lends the client's half (`readAU … (hkCv γc)`), whose agreement with the backend's
half gives the value (`hkC_read`). A timer commit's hook stores the writer's pair `mm'` (what `metaTMR` tracks); its
bbolt commit moves `mc := mm'`, which the protocol accepts because in the window `mm' = γ.m0` (`meta_commit_win`), by
route (i): the stored index is `γ.m0.1` (`consInvAt`), and the stored term agrees with the opened one by
`srvCIPair_agree` (the writer's certificate, `metaTMR`'s, against the opened pair's, `m0Cert`). `metaSnap_timer_read`
composes the session: the reader at `bootView` reads, after the timer's commit, the bytes `encMeta γ.m0.*`.

What a proof of the law adds over this prototype: the backend invariant's half and `hkRd` threaded through
`InvBackend`'s sessions (writeback of the hook's leftovers), the two read rules' specs, `metaWinOk` and the half in
`consInvAt`/`consFrozen`/`retiredInv`, `m0Cert` kept in `metaTMR`, and the conjunct `w = true → mi ≠ 0` in `consInvAt`.

Defs tier. Each definition's invariant: **I-L**. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPairLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.WritebackLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.storage backend

/-! ## The producer end: the backend's committed hook-key view -/

section pure

/-- (I-L) **The readers see the hook's non-open-value keys as committed**: on every hook key that is not an
open-value key (`P.ok`; etcd's consistent index, term and raft term, which only the hook writes) the readers' view
(committed data with the read buffer over it) is the committed data's. Holds after every commit (`hkRd_commitSt`: the
read buffer is reset), and is what the backend's invariant keeps for the read rule. -/
def hkRd (P : BParams) (st : BSess) : Prop :=
  ∀ n k, P.hk n k = true → P.ok n k = false → viewOf P st n k = dget st.C n k

/-- A commit leaves the readers at the committed data (whatever it commits). -/
theorem hkRd_commitSt (P : BParams) (st : BSess) (C' : Data) (tx' : Loc) (cnt' : BCnt) :
    hkRd P (backend.commitSt st C' tx' cnt') := by
  intro n k _ _
  have h := vOf_resetC P C' st.R
  exact congrFun (congrFun h n) k

/-- (I-L) **The write buffer's non-open-value hook keys hold committed values**: every entry of such a key in the
write buffer holds the committed data's value. Not kept on its own: it is `sessWf`'s `hkWS ∧ hkSC` out of the hook's
window (`hkWC_of_sessWf`), which is where the write-back runs (`Unlock`). The open-value key (the lease-primary claim,
which the apply thread writes outside the hook) is excluded: its buffer entry holds the staged value until the next
commit. -/
def hkWC (P : BParams) (st : BSess) : Prop :=
  ∀ n k, P.hk n k = true → P.ok n k = false → ∀ i, P.BT.lookup n = some i → ∀ v,
    lastVal (bkOf st.W.bks i) k = some v → dget st.C n k = some v

/-- **Out of the hook's window the write buffer's non-open-value hook keys are committed**: the entry is the writer's
value (`hkWS`), and the writer's value is the committed one (`hkSC`). -/
theorem hkWC_of_sessWf {P : BParams} {st : BSess} (h : sessWf P st) (hw : st.cnt.hw = false) : hkWC P st :=
  fun n k hk hok i hi v hv =>
    (sessWf_hkSC h n k hk hok hw).symm.trans (sessWf_hkWS h n k hk i hi v hv)

/-- **A write-back keeps the readers at the committed hook keys**, given the write buffer's hook keys committed
(`hkWC`): the write-back puts the write buffer over the readers' view (`vOf_writeback`). -/
theorem hkRd_writeback {P : BParams} {st : BSess} (h : hkRd P st) (hw : hkWC P st) : hkRd P (wbSt P st) := by
  intro n k hk hok
  have hV : viewOf P (wbSt P st) = ovB P.BT st.W.bks (viewOf P st) := vOf_writeback P st.C st.W st.R
  rw [hV]
  have hC : (wbSt P st).C = st.C := rfl
  rw [hC]
  unfold ovB
  cases hb : P.BT.lookup n with
  | none => simp only [Option.bind_none, Option.none_or]; exact h n k hk hok
  | some i =>
    simp only [Option.bind_some]
    cases hl : lastVal (bkOf st.W.bks i) k with
    | none => simp only [Option.none_or]; exact h n k hk hok
    | some v => simp only [Option.some_or]; exact (hw n k hk hok i hb v hl).symm

/-- **What a reader reads of the meta keys**: the committed pair's encoding. -/
theorem hkRd_meta {P : BParams} {st : BSess} {m : MetaCI} (hP : ciKeys P) (h : hkRd P st)
    (hm : metaIs st.C m) :
    viewOf P st schema.metaName schema.ciKeyBytes = encMeta m.1 ∧
      viewOf P st schema.metaName schema.termKeyBytes = encMeta m.2 := by
  have h1 := ciKeys_hk hP (Or.inl rfl)
  have h2 := ciKeys_hk hP (Or.inr rfl)
  -- the index and term keys are not the open-value key (`okKey`)
  have o1 : P.ok schema.metaName schema.ciKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  have o2 : P.ok schema.metaName schema.termKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  exact ⟨(h _ _ h1 o1).trans hm.1, (h _ _ h2 o2).trans hm.2⟩

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-L) **The committed meta view**, one half: the backend invariant's, or the apply protocol's. -/
abbrev hkCv (γc : GName) (m : MetaCI) : IProp GF := ghostVar γc (1 : Qp).half m

/-- The two halves agree, both kept. -/
theorem hkCv_agree (γc : GName) (a b : MetaCI) :
    hkCv (GF := GF) γc a -∗ hkCv γc b -∗ ⌜a = b⌝ ∗ hkCv γc a ∗ hkCv γc b := by
  iintro Ha Hb
  icombine Ha Hb gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iframe Ha Hb
  ipureintro; rfl

/-- (I-L) **The backend invariant's part**: its half at the committed pair, the readers at the committed data. -/
def hkCBk (γc : GName) (P : BParams) (st : BSess) : IProp GF :=
  iprop(∃ m : MetaCI, hkCv γc m ∗ ⌜metaIs st.C m ∧ hkRd P st⌝)

/-- **The read rule's linearization point** (producer end): the reader's atomic update lends the client's half; the
backend's half agrees, so the reader's continuation gets the bytes the readers' view holds, and both halves go back. -/
theorem hkC_read (γc : GName) (P : BParams) (st : BSess) (hP : ciKeys P) (E : CoPset)
    (Ψ : MetaCI → IProp GF) :
    hkCBk γc P st -∗ readAU E (hkCv γc) Ψ -∗
      |={⊤}=> hkCBk γc P st ∗ ∃ m : MetaCI,
        ⌜viewOf P st schema.metaName schema.ciKeyBytes = encMeta m.1 ∧
          viewOf P st schema.metaName schema.termKeyBytes = encMeta m.2⌝ ∗ Ψ m := by
  iintro Hb HAU
  iunfold hkCBk at Hb
  icases Hb with ⟨%mb, Hb, %Hm⟩
  iunfold readAU at HAU
  imod HAU with ⟨%m, Hc, Hcl⟩
  icases hkCv_agree γc mb m $$ Hb Hc with ⟨%Heq, Hb, Hc⟩
  subst Heq
  imod Hcl $$ Hc with HΨ
  imodintro
  isplitl [Hb]
  · iunfold hkCBk
    iexists mb
    iframe Hb
    ipureintro; exact Hm
  iexists mb
  iframe HΨ
  ipureintro
  exact hkRd_meta hP Hm.2 Hm.1

/-- **The commit moves the view** (producer end): the commit of the writer's contents `C'` holding the pair `m'`
moves both halves to `m'`, the readers at `C'`. -/
theorem hkC_commit (γc : GName) (P : BParams) (st : BSess) (C' : Data) (tx' : Loc) (cnt' : BCnt) (m' : MetaCI)
    (hm' : metaIs C' m') (mc : MetaCI) :
    hkCBk (GF := GF) γc P st -∗ hkCv γc mc ==∗ hkCBk γc P (backend.commitSt st C' tx' cnt') ∗ hkCv γc m' := by
  iintro Hb Hc
  iunfold hkCBk at Hb
  icases Hb with ⟨%mb, Hb, -⟩
  imod ghostVar_update_halves m' $$ Hb Hc with ⟨Hb, Hc⟩
  imodintro
  iframe Hc
  iunfold hkCBk
  iexists m'
  iframe Hb
  ipureintro
  exact ⟨hm', hkRd_commitSt P st C' tx' cnt'⟩

/-! ## The consumer end: the apply protocol's one fact -/

/-- (I-L) **The protocol's fact of the committed pair** (one fact, every phase): at a boot window state it is the
opened pair. -/
def metaWinOk (γ : ApplyNames) (s : ApplyState) (mc : MetaCI) : Prop := bootWinSt γ s → mc = γ.m0

/-- (I-L) **Route (i)'s certificate of the opened pair** (persistent): the opened index is 0, or the opened pair is a
committed entry. `metaTMR` has it at the open (its stored pair is `γ.m0` then); a proof keeps it there. -/
def m0Cert (cl : Cluster) (γ : ApplyNames) : IProp GF :=
  iprop(⌜γ.m0.1 = W64 0⌝ ∨ □ srvCIPair cl γ.m0.1 γ.m0.2)

/-- In the window the stored index (`consInvAt`'s `mi`) is the opened one. -/
theorem mi_win {γ : ApplyNames} {s : ApplyState} {mi : w64}
    (Hmk : s.k ≠ W64 0 → uint.Z mi ≤ uint.Z s.k) (Hk0 : s.k = W64 0 → mi = γ.m0.1)
    (Hw0 : uint.Z γ.m0.1 ≤ uint.Z mi) (hs : bootWinSt γ s) : mi = γ.m0.1 := by
  by_cases hk : s.k = W64 0
  · exact Hk0 hk
  · rcases hs.2 with h | h
    · exact absurd h hk
    · have := Hmk hk; rw [h] at this; apply word.unsigned_inj; omega

/-- **The timer's commit keeps the fact** (consumer end, route (i)). The commit stores the writer's pair `mm'` (the
batch lock's `metaTMR`: its index is the protocol's mirror `mi`, its term the opened one or the keys written, and the
pair certified). The protocol's state `s` is whatever the apply thread has reached (the session is the timer's: the
apply thread may have moved `ci` outside the lock). In the window `mm' = γ.m0`: the index by `consInvAt`, the term by
`srvCIPair_agree` against `m0Cert` (opened index not 0), or (opened index 0) because nothing was written (`w = true →
mi ≠ 0`). -/
theorem meta_commit_win (cl : Cluster) (γ : ApplyNames) (s : ApplyState) (mi : w64) (w : Bool) (mm' : MetaCI)
    (hmi : mm'.1 = mi)
    (Hmk : s.k ≠ W64 0 → uint.Z mi ≤ uint.Z s.k) (Hk0 : s.k = W64 0 → mi = γ.m0.1)
    (Hw0 : uint.Z γ.m0.1 ≤ uint.Z mi) (Hwm : w = true → mi ≠ W64 0) :
    wrOwn (GF := GF) γ w ∗ (⌜mm'.2 = γ.m0.2⌝ ∨ wrDone γ) ∗ (⌜mm'.1 = W64 0⌝ ∨ □ srvCIPair cl mm'.1 mm'.2) ∗
      m0Cert cl γ ⊢ wrOwn γ w ∗ ⌜metaWinOk γ s mm'⌝ := by
  iintro ⟨Hw, Ht, Hc, Hc0⟩
  by_cases hs : bootWinSt γ s
  rotate_left
  · iframe Hw; ipureintro; intro h; exact absurd h hs
  have hm := mi_win Hmk Hk0 Hw0 hs
  have h1 : mm'.1 = γ.m0.1 := hmi.trans hm
  by_cases h0 : γ.m0.1 = W64 0
  · -- opened index 0: nothing written, the term is the opened one
    icases Ht with (%Ht | #Hd)
    · iframe Hw; ipureintro; intro _; exact Prod.ext h1 Ht
    · cases w
      · iexfalso
        rw [wrOwn_false]
        iunfold wrDone at Hd
        icases dghostVar_agree γ.wr false _ true _ $$ Hw Hd with %H
        exact absurd H (by decide)
      · exact absurd (hm.trans h0) (Hwm rfl)
  · -- opened index not 0: route (i)
    iunfold m0Cert at Hc0
    icases Hc0 with (%H | #H0)
    · exact absurd H h0
    icases Hc with (%H | #H1)
    · exact absurd (h1 ▸ H) h0
    rw [h1]
    icases srvCIPair_agree cl γ.m0.1 mm'.2 γ.m0.2 $$ [$H1 $H0] with %Ht
    iframe Hw
    ipureintro; intro _; exact Prod.ext h1 Ht

/-- **The reader's linearization point** (consumer end): the reader holds `bootView γ m` (lent by the apply thread at
a window state, `read_boot_au`), the protocol invariant the other half of the state and its half of the committed view
with the fact; the reader then holds the committed view at `m` itself. What turns `readAU … (bootView γ)` into the
backend's `readAU … (hkCv γc)` in a proof of the law. -/
theorem bootView_hkCv (γ : ApplyNames) (γc : GName) (s : ApplyState) (m mc : MetaCI) (hmc : metaWinOk γ s mc) :
    bootView (GF := GF) γ m ∗ ghostVar γ.st (1 : Qp).half s ∗ hkCv γc mc ⊢
      bootView γ m ∗ ghostVar γ.st (1 : Qp).half s ∗ hkCv γc m := by
  iintro ⟨Hv, Hs, Hc⟩
  iunfold bootView at Hv
  icases Hv with ⟨%s1, Hs1, Hcu, %Hw⟩
  icombine Hs1 Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  obtain ⟨hw, rfl⟩ := Hw
  rw [hmc hw]
  iframe Hs Hc
  iunfold bootView
  iexists s1
  iframe Hs1 Hcu
  ipureintro; exact ⟨hw, rfl⟩

/-- **Step 0 part 2, composed: a timer session and a window read.** At the protocol state `s` (any: the reader's
`bootView γ m` puts it in the window), the timer's commit of `C'` with the writer's pair `mm'` (`metaTMR`'s facts, the
mirror `mi`) moves the committed view (`hkC_commit`, `meta_commit_win`); then a reader's read at its linearization
point (`hkC_read`, through `bootView_hkCv`) gets the opened pair's bytes. -/
theorem metaSnap_timer_read (cl : Cluster) (γ : ApplyNames) (γc : GName) (P : BParams) (hP : ciKeys P)
    (st : BSess) (C' : Data) (tx' : Loc) (cnt' : BCnt) (s : ApplyState) (mi : w64) (w : Bool) (mc mm' m : MetaCI)
    (hC' : metaIs C' mm') (hmi : mm'.1 = mi)
    (Hmk : s.k ≠ W64 0 → uint.Z mi ≤ uint.Z s.k) (Hk0 : s.k = W64 0 → mi = γ.m0.1)
    (Hw0 : uint.Z γ.m0.1 ≤ uint.Z mi) (Hwm : w = true → mi ≠ W64 0) :
    hkCBk γc P st ∗ hkCv γc mc ∗ wrOwn (GF := GF) γ w ∗ (⌜mm'.2 = γ.m0.2⌝ ∨ wrDone γ) ∗
      (⌜mm'.1 = W64 0⌝ ∨ □ srvCIPair cl mm'.1 mm'.2) ∗ m0Cert cl γ ∗
      bootView γ m ∗ ghostVar γ.st (1 : Qp).half s ==∗
    hkCBk γc P (backend.commitSt st C' tx' cnt') ∗ wrOwn γ w ∗ bootView γ m ∗ ghostVar γ.st (1 : Qp).half s ∗
      hkCv γc mm' ∗ ⌜metaWinOk γ s mm'⌝ ∗
      ⌜viewOf P (backend.commitSt st C' tx' cnt') schema.metaName schema.ciKeyBytes = encMeta m.1 ∧
        viewOf P (backend.commitSt st C' tx' cnt') schema.metaName schema.termKeyBytes = encMeta m.2⌝ := by
  iintro ⟨Hb, Hc, Hw, Ht, Hcert, Hc0, Hv, Hs⟩
  -- the commit (`hkC_commit`'s step): both halves move to `mm'`, the readers at `C'`
  iunfold hkCBk at Hb
  icases Hb with ⟨%mb0, Hb, -⟩
  imod ghostVar_update_halves mm' $$ Hb Hc with ⟨Hb, Hc⟩
  have Hm : metaIs C' mm' ∧ hkRd P (backend.commitSt st C' tx' cnt') := ⟨hC', hkRd_commitSt P st C' tx' cnt'⟩
  icases meta_commit_win cl γ s mi w mm' hmi Hmk Hk0 Hw0 Hwm $$ [$Hw $Ht $Hcert $Hc0] with ⟨Hw, %Hok⟩
  icases bootView_hkCv γ γc s m mm' Hok $$ [$Hv $Hs $Hc] with ⟨Hv, Hs, Hc⟩
  -- the read (`hkC_read`'s step): the backend's half agrees with the reader's
  icases hkCv_agree γc mm' m $$ Hb Hc with ⟨%Heq, Hb, Hc⟩
  -- `m` (the window's pair, `γ.m0`) is the committed `mm'`
  imodintro
  iframe Hw Hs Hv
  isplitl [Hb]
  · iunfold hkCBk; iexists mm'; iframe Hb; ipureintro; exact Hm
  isplitl [Hc]
  · rw [Heq]; iexact Hc
  ipureintro
  refine ⟨Hok, ?_⟩
  rw [← Heq]
  exact hkRd_meta hP Hm.2 Hm.1

end ghost

end EtcdGrove
end Perennial
