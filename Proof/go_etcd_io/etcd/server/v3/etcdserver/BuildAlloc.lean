/-
**The server's construction: the ghost allocations** (unit N2 of the server-construction unit;
statements placed at stage N0, 2026-10-16; D13 and D13a-d, `notes/decisions.md`). Lean-first (no
Rocq counterpart). The statements are the interface `NewServer`'s proof (unit N1) uses; their
proofs are unit N2's.

* `srvReadNamesFresh_alloc`: the read names, fresh (`InvBuild.lean`), chosen before
  `newRaftNode` (D13a), at the given raft names and KV start values.
* `kvInv_alloc_boot`: the KV invariant at the bootstrap log, from the client's half of raft's
  committed log (`allocClientBoot`'s continuation output `rLog γ bootLog`), and the client's
  `etcdKV` at the bootstrap log's model.
* `kvCertInv_alloc`: the certificates' invariant, from the store's certificate authority (which
  `mvcc.New` returns, D13a) and the certified length's half.
* `srvIndices_alloc`: the applied and committed indices' invariants and the term's, at index `0`.
* `srvMintInv_alloc`: the mints, from `allocClientBoot`'s fresh-token authorities and raft's read
  credits.
* `consInv_alloc` (in `InvApply.lean` since D22 receiver epochs S7f, 2026-10-23): the apply
  protocol's invariant over a fresh consistent index (for whoever discharges `bootstrap`'s contract,
  `InvBoot.lean`: the backend's batch lock's resource names the protocol's names, so they exist
  before the backend does).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBuild

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

end alloc

section allocG4
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- A ghost variable's whole as its two halves. -/
theorem buildGhostVarHalves {A : Type} [Pos.Countable A] (γ : GName) (a : A) :
    ghostVar (GF := GF) γ 1 a ⊢ ghostVar γ (1 : Qp).half a ∗ ghostVar γ (1 : Qp).half a := by
  have h := ghostVar_split (GF := GF) γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact wand_entails h

end allocG4

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


/-- A mono nat's whole authority as its two halves. -/
theorem buildMonoNatHalves (γ : GName) (n : Nat) :
    monoNatAuthOwn (GF := GF) γ 1 n ⊢
      monoNatAuthOwn γ (1 : Qp).half n ∗ monoNatAuthOwn γ (1 : Qp).half n := by
  have hf := (monoNatAuthOwn_fractional (GF := GF) γ n).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf
  exact hf.1

end alloc

section allocG3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- Conf-change entries claim nothing (D19c). -/
theorem entryClaims_conf (γi : IdNames) :
    ∀ l : List EntryModel, (∀ m ∈ l, m.typ ≠ W32 0) →
      ⊢ [∗list] m ∈ l, entryClaim (GF := GF) γi m
  | [], _ => by
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | m :: l, h => by
    iapply BigSepL.bigSepL_cons.2
    isplitr
    · iunfold entryClaim
      ileft; ipureintro; left; exact h m (by simp)
    · iapply entryClaims_conf γi l (fun m' hm => h m' (by simp [hm]))

end allocG3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


/-- **The bootstrap log's entries, as the server's** (2026-10-27): consecutive from index `1`,
conf changes. -/
theorem bootEntries_ok (ps : List w64) (bootLog : List EntryM) (hboot : srvBootLogOk ps bootLog) :
    srvIdxOkW (W64 0) (bootEntries bootLog) ∧ ∀ m ∈ bootEntries bootLog, m.typ = W32 1 := by
  obtain ⟨-, -, hk⟩ := hboot
  have hent : ∀ (n : Nat) (m : EntryModel), (bootEntries bootLog)[n]? = some m →
      uint.Z m.index = (n : Int) + 1 ∧ m.typ = W32 1 ∧ isConfChangeEncoding m.data := by
    intro n m hm
    unfold bootEntries at hm
    rw [List.getElem?_map] at hm
    cases he : bootLog[n]? with
    | none => rw [he] at hm; simp at hm
    | some e =>
      rw [he] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      obtain ⟨-, hi, ht, ⟨cm, hd, -⟩⟩ := hk n e he
      refine ⟨hi, ht, ?_⟩
      unfold isConfChangeEncoding
      show (ccDecodeV1 e.Data').isSome = true
      rw [hd]; rfl
  refine ⟨fun n m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨hi, ht, hc⟩ := hent n m hm
    refine ⟨?_, Or.inr ⟨ht, hc⟩⟩
    rw [hi]; word
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    exact (hent n m hn).2.1

end alloc

section allocG2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The KV invariant at the bootstrap log** (a new cluster: the server's start log empty, its
start index `0`, the consistent index `0`, the base chain, a non-empty start log): from the
server's log of requested entries at the cluster's bootstrap log (`srvLogInv_alloc`'s; 2026-10-27,
until then the client's half of raft's committed log), each a conf change of id `0` that
`applyConfChange` takes (`hcc`), and the KV state's variable at the bootstrap log's model, the
invariant and the clients' `etcdKV` (#90, ledger 2026-12-08, step 3: in every lease mode; in a cluster that
grants leases the workload puts it in the clients' invariant, `kvHalfInv`, whose updates give the lease right), and (#90) the deposits' variable `γk.dep` at no id, half in the
deposits' invariant `kvDepInv` (no deposit: the bootstrap log grants no lease). (2026-11-05, H-rr1) The start log and the bootstrap log at most `2 ^ 61` long (`hsm`:
the invariant's size facts, `kvLogSmall`). -/
theorem kvInv_alloc_boot (γs : ServerRaftNames) (γk : KVNames) (ps : List w64) (E : CoPset)
    (hpre : γs.pre = []) (hai : γs.ai0 = W64 0) (hboot : srvBootLogOk ps γs.raft.boot)
    (hcc : ∀ e ∈ γs.raft.boot, ccIdOf e.Data' = W64 0 ∧ ccBootOk γs.raft.cfg e.Data')
    (hc0 : γk.c0 = W64 0) (hch : γk.ch0 = apply.alarmChain false false false)
    (hlog : γk.log0 ≠ []) (hln : mvcc.LogNoLease γk.log0) (hlk : mvcc.LogPutsLe etcdKeyMax γk.log0)
    (hrl : γk.rlog = γs.raft.log) (hao : γs.raft.authOn = false) (hmt : γk.lt.mt = γs.raft.mt)
    (hsm : γk.log0.length ≤ 2 ^ 61 ∧ γs.raft.boot.length ≤ 2 ^ 61)
    -- (lease-mono3 step 2) the grant prefixes' condition of the names
    (hpo : kvPfxOk γk)
    -- (FIT (A) step 2) the cluster's workload pin, its start log within it
    (wl : Option KVWl) (hwl : ∀ w, wl = some w → mvcc.LogIn w.keys w.valMax γk.log0) :
    ⊢ srvRLog (GF := GF) γs (bootEntries γs.raft.boot) -∗
      ghostVar γk.st 1 (kvModelSt γk (bootEntries γs.raft.boot)) -∗ kvWlIs γk wl -∗
      ghostVar γk.dep 1 ([] : List w64) ={E}=∗
      kvInvOff γs γk ∗ etcdKV γk (kvModelSt γk (bootEntries γs.raft.boot)) := by
  generalize hbl : γs.raft.boot = bootLog at hboot hcc hsm ⊢
  iintro HL Hv #Hpin Hdep
  icases buildGhostVarHalves γk.st _ $$ Hv with ⟨Hv1, Hv2⟩
  -- the other half: the clients' (#90, ledger 2026-12-08, step 3: in every lease mode)
  ihave Hv2 : etcdKV γk (kvModelSt γk (bootEntries bootLog)) $$ [Hv2]
  · iunfold etcdKV; iexact Hv2
  -- (#90) the deposits' invariant, with no deposit
  icases buildGhostVarHalves γk.dep _ $$ Hdep with ⟨Hd1, Hd2⟩
  imod inv_alloc kvDepN E (iprop(∃ D : List w64, ghostVar γk.dep (1 : Qp).half D ∗
      [∗list] i ∈ D, depositAU γk i)) $$ [Hd2] with #Hsh
  · inext
    iexists []
    iframe Hd2
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  have hent : ∀ (n : Nat) (m : EntryModel), (bootEntries bootLog)[n]? = some m →
      uint.Z m.index = (n : Int) + 1 ∧ m.typ = W32 1 ∧ isConfChangeEncoding m.data ∧
        ccIdOf m.data = W64 0 := by
    obtain ⟨-, -, hk⟩ := hboot
    intro n m hm
    unfold bootEntries at hm
    rw [List.getElem?_map] at hm
    cases he : bootLog[n]? with
    | none => rw [he] at hm; simp at hm
    | some e =>
      rw [he] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      obtain ⟨-, hi, ht, ⟨cm, hd, -⟩⟩ := hk n e he
      refine ⟨hi, ht, ?_, (hcc e (List.mem_of_getElem? he)).1⟩
      unfold isConfChangeEncoding
      show (ccDecodeV1 e.Data').isSome = true
      rw [hd]; rfl
  have hent' := hent
  have hok : plainLog (bootEntries bootLog) ∧ srvIdxOkW γs.ai0 (bootEntries bootLog) ∧
      uint.Z γk.c0 ≤ uint.Z γs.ai0 ∧
      γk.ch0 = apply.alarmChain false false false ∧ (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) := by
    refine ⟨?_, ?_, ?_, hch, hlog, hln⟩
    · intro m hm
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
      obtain ⟨-, ht, -⟩ := hent n m hn
      intro h0
      rw [ht] at h0
      exact absurd h0 (by decide)
    · intro n m hm
      obtain ⟨hi, ht, hc, -⟩ := hent n m hm
      refine ⟨?_, Or.inr ⟨ht, hc⟩⟩
      rw [hai, hi]; word
    · rw [hc0, hai]; word
  -- the workload facts of the boot log (D19c): conf changes of id `0`, nothing claimed
  have hshape : logShape .none (bootEntries bootLog) := by
    intro m hm
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    obtain ⟨-, ht, -, hid⟩ := hent' n m hn
    refine ⟨fun h0 => ?_, fun _ => hid⟩
    rw [ht] at h0; exact absurd h0 (by decide)
  -- (audit phase B3) every conf change of the boot log is one `applyConfChange` takes
  have hccl : ccLogOk γs.raft (bootEntries bootLog) := by
    intro m hm _
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    obtain ⟨-, -, hk⟩ := hboot
    unfold bootEntries at hn
    rw [List.getElem?_map] at hn
    cases he : bootLog[n]? with
    | none => rw [he] at hn; simp at hn
    | some e =>
      rw [he] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      exact ccPolOk_of_boot _ _ (hcc e (List.mem_of_getElem? he)).2
  ihave #Hcl := entryClaims_conf (GF := GF) γk.ids (bootEntries bootLog) (fun m hm => by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    obtain ⟨-, ht, -, -⟩ := hent' n m hn
    rw [ht]; decide)
  iunfold kvInvOff
  imod inv_alloc kvMainN E (iprop(∃ L : List EntryModel,
      srvRLog γs L ∗ ghostVar γk.st (1 : Qp).half (kvModelSt γk L) ∗
      ⌜plainLogM γk.lm L ∧ srvIdxOkW γs.ai0 L ∧ uint.Z γk.c0 ≤ uint.Z γs.ai0 ∧
        γk.ch0 = apply.alarmChain false false false ∧ (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧ cmpLogOk γk L ∧
        γk.rlog = γs.raft.log ∧ γs.raft.authOn = false ∧ kvLogSmall γk L⌝ ∗
        kvWorkOff γs.raft γk L ∗ kvGrantDep γk L))
    $$ [HL Hv1 Hd1] with #Hinv
  · inext
    iexists bootEntries bootLog
    iframe Hv1
    isplitl [HL]
    · iexact HL
    isplitr
    · ipureintro
      exact ⟨plainLogM_of _ _ hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2,
        cmpLogOk_plain _ _ hok.1, hrl, hao, ⟨hsm.1, by unfold bootEntries; simpa using hsm.2⟩⟩
    have hconf : ∀ m ∈ bootEntries bootLog, m.typ ≠ W32 0 := by
      intro m hm
      obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
      obtain ⟨-, ht, -, -⟩ := hent' n m hn
      rw [ht]; decide
    isplitr
    rotate_left
    · iunfold kvGrantDep
      isplitr
      · iapply kvGrantIds_nil γk _ (logRevGrantIds_none _ _ hconf) hpo
      iunfold kvDepHalf
      have hd0 : depIds γk (kvModelSt γk (bootEntries bootLog)) = [] := by
        unfold depIds kvModelSt
        rw [kvLeases_plain_none γk _ (plainLogM_of _ _ hok.1)]
        split <;> rfl
      rw [hd0]
      iexact Hd1
    iunfold kvWorkOff
    isplitr
    · ipureintro
      exact ⟨logShape_mono _ _ hshape, hccl, fun m hm => entryPutsOk_conf m (hconf m hm), hlk,
        fun m hm => attrEntryOk_conf _ m (hconf m hm)⟩
    isplitr
    · iexact Hcl
    · iexists wl; iframe Hpin; ipureintro
      exact fun w hw => ⟨hwl w hw, fun m hm => entryInW_conf w m (hconf m hm)⟩
  imodintro
  iframe Hinv
  isplitl []
  · isplitr
    · iunfold kvDepInv; iexact Hsh
    · ipureintro; exact hmt
  iexact Hv2

end allocG2

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


/-- **The certificates' invariant**: from the store's certificate authority (empty), the
certified length's half at the start log's length, and the empty log committed. -/
theorem kvCertInv_alloc (γs : ServerRaftNames) (γk : KVNames) (E : CoPset)
    (h2 : 2 ≤ γk.log0.length) :
    ⊢ ghostMapAuth (GF := GF) γk.cok 1 (∅ : GMap w64 mvcc.Log) -∗
      ghostVar γk.hi (1 : Qp).half γk.log0.length -∗ srvRLogLb γs [] ={E}=∗
      kvCertInvOff γs γk := by
  iintro HC Hhi #HL
  iunfold kvCertInvOff
  iapply inv_alloc kvcN E
  inext
  iexists ∅, γk.log0.length, []
  iframe HC Hhi HL
  ipureintro
  refine ⟨?_, h2⟩
  intro n l hn
  simp at hn

open Iris.ProofMode in
/-- (#90 LT, B9; ledger Session 32) **LT's mark at the start** (`appliedFloor_init`'s, for `srvIndices_alloc(M|R)`):
`NewLessor`'s first anchor `(0, a0, D)` at the index `a`, its lower bound and its certificate (`ltPsi`), by the
cluster. -/
theorem ltMarkIf_init (E : apply.AEnv GF) (γr : ReadNames) (a : w64) (a0 : Nat) (D : List w64)
    (ha : a0 = uint.nat a) (h0 : uint.nat γr.raft.ai0 ≤ uint.nat a) :
    lease.ltAncLb (GF := GF) (mvcc.api.mvccLeases E.γ) [(0, a0, D)] ∗ ltPsi γr (a0, D) ⊢ ltMarkIf E γr a := by
  cases h : E.lg
  · rw [ltMarkIf_off E γr a h]
    iintro -
    itrivial
  · rw [ltMarkIf_on E γr a h]
    iintro ⟨#Hlb, #Hp⟩
    iapply ltMark_init _ γr a [(0, a0, D)] (0, a0, D) rfl ha h0
    iframe Hlb
    iunfold ltPsi at Hp
    icases Hp with ⟨#Hp, -⟩
    iunfold ltDomAt
    iexact Hp

/-- **The indices' invariants at index `0`** (the server's start index `0`): from the three
atomics at `0` (the zero fields of the `EtcdServer` literal), the indices' fresh authorities, the
applied logs' empty map, the pending flag, the store's certificate of the start log and the empty
log committed: the applied index's invariant with the apply thread's half and the start log
applied at `0`; the committed index's with the writer's half; the term's. -/
theorem srvIndices_alloc (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Ec : CoPset)
    (hai : γr.raft.ai0 = W64 0) (c : w64) :
    ⊢ sync.atomic.ownUint64 (srvAppliedIndexAddr s) (DFrac.own 1) (W64 0) -∗
      sync.atomic.ownUint64 (srvCommittedIndexAddr s) (DFrac.own 1) (W64 0) -∗
      sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) (W64 0) -∗
      monoNatAuthOwn γr.applied 1 0 -∗ monoNatAuthOwn γr.committed 1 0 -∗
      ghostMapAuth γr.logs 1 (∅ : GMap w64 mvcc.Log) -∗ ghostVar γr.pend 1 false -∗
      srvApi.kvLogLb E.γs γr.kv.log0 -∗ srvRLogLb γr.raft [] -∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗
      lease.ltAncLb (mvcc.api.mvccLeases E.γ) [(0, uint.nat γr.raft.ai0, ([] : List w64))] ={Ec}=∗
      srvAppliedInv s E γr ∗ srvAppliedOwn γr (W64 0) ∗ appliedLogAt γr (W64 0) γr.kv.log0 ∗
      srvCommittedInv s γr ∗ srvCommittedOwn γr (W64 0) ∗
      inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) := by
  iintro Hai Hci Hti Hap Hcm Hlogs Hpend #Hcert #HL Hcl #HlLb
  have h0 : uint.nat (W64 0) = 0 := rfl
  -- (#90 S7b, pg34) T3′'s floor at `0`: the empty log claims `0`
  ihave Hfl := appliedFloor_init E γr (W64 0) c [] (by rw [hai]; simp) (by simp)
    (by have := kvClaim_le_length γr.kv [] (by simp); simp at this; word) $$ [Hcl]
  · iframe Hcl HL
    -- (#90 LT, B9) LT's mark at `0`: `NewLessor`'s first anchor, no lease at the start (`ltPsi_start`)
    iapply ltMarkIf_init E γr (W64 0) (uint.nat γr.raft.ai0) [] (by rw [hai]) (by simp [hai])
    iframe HlLb
    iapply ltPsi_start
    iexact HL
  icases buildMonoNatHalves γr.applied 0 $$ Hap with ⟨Hap1, Hap2⟩
  icases buildMonoNatHalves γr.committed 0 $$ Hcm with ⟨Hcm1, Hcm2⟩
  icases buildGhostVarHalves γr.pend false $$ Hpend with ⟨Hp1, Hp2⟩
  imod ghost_map_insert_persist (W64 0) γr.kv.log0 (GMap.lookup_empty _) $$ Hlogs with ⟨Hlogs, #Hlog0⟩
  imod inv_alloc srvN Ec (iprop(∃ t : w64,
      sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t)) $$ [Hti] with #Hterm
  · inext; iexists W64 0; iexact Hti
  imod inv_alloc srvN Ec (iprop(∃ v : w64,
      sync.atomic.ownUint64 (srvCommittedIndexAddr s) (DFrac.own 1) v ∗
      monoNatAuthOwn γr.committed (1 : Qp).half (uint.nat v) ∗
      (∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜uint.Z v ≤ uint.Z γr.raft.ai0 + L.length⌝)))
    $$ [Hci Hcm1] with #Hcinv
  · inext
    iexists W64 0
    rw [h0]
    iframe Hci Hcm1
    iexists []
    iframe HL
    ipureintro; rw [hai]; simp
  imod inv_alloc srvN Ec (srvAppliedBody s E γr)
    $$ [Hai Hap1 Hlogs Hp1 Hfl] with #Hainv
  · inext
    iunfold srvAppliedBody
    iexists W64 0, W64 0, γr.kv.log0, (∅ : GMap w64 mvcc.Log).insert (W64 0) γr.kv.log0, false
    rw [h0]
    iframe Hai Hap1 Hlogs Hp1 Hcert Hfl
    isplitr
    · ipureintro
      refine ⟨Int.le_refl _, ?_⟩
      constructor
      · intro k L' hk
        rw [GMap.lookup_insert_Some] at hk
        rcases hk with ⟨rfl, -⟩ | ⟨-, hk⟩
        · left; exact Int.le_refl _
        · simp at hk
      · intro k k' L1 L2 h1 h2 _
        rw [GMap.lookup_insert_Some] at h1 h2
        rcases h1 with ⟨-, rfl⟩ | ⟨-, h1⟩
        · rcases h2 with ⟨-, rfl⟩ | ⟨-, h2⟩
          · exact List.prefix_refl _
          · simp at h2
        · simp at h1
    isplitr
    · iunfold appliedLogAt; iexact Hlog0
    iunfold kvLogsOk
    iexists []
    iframe HL
    ipureintro
    intro k L' hk
    rw [GMap.lookup_insert_Some] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    · refine ⟨[], List.prefix_refl _, ?_, rfl⟩
      rw [hai]; simp
    · simp at hk
  imodintro
  unfold srvAppliedInv srvCommittedInv srvAppliedOwn srvCommittedOwn
  iframe Hainv Hcinv Hterm
  rw [h0]
  iframe Hap2 Hp2 Hcm2
  iunfold appliedLogAt; iexact Hlog0

end alloc

section allocG1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The proposals' mint, allocated** (`srvPropMint`; the cluster's since stage M4, 2026-10-19):
from raft's fresh-data authority (empty; `allocClientBoot`'s continuation output). -/
theorem srvPropMint_alloc (γ : ServerRaftNames) (γi : IdNames) (E : CoPset) :
    ⊢ ghostMapAuth (GF := GF) γ.raft.fresh 1 (∅ : GMap (List w8) Unit) ={E}=∗
      srvPropMint γ γi := by
  iintro HF
  iunfold srvPropMint
  iapply inv_alloc srvMintN E
  inext
  iexists ∅
  iframe HF
  iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2
  itrivial

end allocG1

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


/-- **The mints** (`srvMintInv`): the cluster's proposals' mint and read contexts (stage M4,
2026-10-19: allocated once for the cluster, `srvClusterBoot_alloc`). (2026-10-30, the repair: no
read credits; until then also the member's share of the cluster's, `2 ^ 48`. Until M4 from raft's
fresh-data and fresh read-context authorities and its whole read budget.) -/
theorem srvMintInv_alloc (ρ : ReqNames) (E : CoPset) :
    ⊢ srvPropMint (GF := GF) ρ.raft ρ.ids -∗ srvRdCtxInv ρ.raft ρ.ids.issued ={E}=∗
      srvMintInv ρ := by
  iintro #HP #HR
  imod srvRdFreshInv_alloc ρ.raft ρ.ids E $$ HR with #Hrd
  iunfold srvMintInv
  iframe HP Hrd

end alloc

end EtcdGrove
end Perennial
