/-
**The discovery service's KV, shared by the machines that write it** (discovery, 2026-12-28): an invariant of the clients' half of
the KV's state, whose log is written only from a fixed table (`DiscoveryPuts.lean`), with the list of its changes. From it, what the
specs of its clients take: the size's write (`MainDiscoverySize.lean`, `discSizeShare`), and a member's reads and registration and the
law of the data (`v3discovery`'s `discReads`, `discPuts`, `discLaw`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DiscoveryTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxHV
public import Proof.go_etcd_io.etcd.client.v3.KVPast
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace disc

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver etcd_dist_client
open go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section pure
variable [GooseExts]

/-- **A state of a KV written only from the table `W`.** -/
structure StW (W : List (GoString × GoString)) (σ : KVState) : Prop where
  comp : σ.compacted = 0
  base : σ.base = storeOf []
  puts : PutsOf W σ.log

theorem StW.eq {W : List (GoString × GoString)} {σ : KVState} (h : StW W σ) : σ = kvStateOf σ.log σ.leases := by
  obtain ⟨c, b, chs, lt⟩ := σ
  obtain ⟨h1, h2, -⟩ := h
  simp only at h1 h2
  subst h1 h2
  rfl

theorem StW.of_log {W : List (GoString × GoString)} {L : mvcc.Log} (h : PutsOf W L) (lt : LeaseTable) : StW W (kvStateOf L lt) := by
  have h0 := h.1
  refine ⟨rfl, ?_, by rw [kvStateOf_log L h0]; exact h⟩
  cases L with
  | nil => simp at h0
  | cons c L =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0; rfl

/-- A state such a state extends is one. -/
theorem StW.past {W : List (GoString × GoString)} {σ σ' : KVState} (h : StW W σ') (hc : σ.compacted = σ'.compacted)
    (hb : σ.base = σ'.base) (hp : σ.changes <+: σ'.changes) : StW W σ :=
  ⟨hc.trans h.comp, hb.trans h.base, h.puts.prefix ((List.prefix_cons_inj _).2 hp) (by simp [KVState.log])⟩

theorem StW.put {W : List (GoString × GoString)} {σ : KVState} (h : StW W σ) {k v : GoString} (hp : (k, v) ∈ W) :
    StW W (kvOpStep (.put (putKeyOp k v)) σ) ∧ σ.changes <+: (kvOpStep (.put (putKeyOp k v)) σ).changes := by
  obtain ⟨L', lt', he, hL, hp⟩ := step_puts h.puts σ.leases hp
  constructor
  · rw [h.eq, he]; exact StW.of_log hL lt'
  · have h1 : (kvOpStep (.put (putKeyOp k v)) σ).changes = L'.drop 1 := by rw [h.eq, he]; rfl
    have h2 : σ.changes = σ.log.drop 1 := rfl
    rw [h1, h2]
    obtain ⟨t, ht⟩ := hp
    exact ⟨t, by rw [← ht]; rfl⟩

theorem StW.law {tok : GoString} {size : w64} {W : List (GoString × GoString)} (hW : TableOk tok size W) {σ : KVState}
    (h : StW W σ) (hl : σ.log.length ≤ 2 ^ 62) : v3discovery.DiscLaw tok size σ := by
  rw [h.eq]; exact discLaw_of_puts hW h.puts hl σ.leases

/-- **Every registration is the table's.** -/
theorem StW.reg {tok : GoString} {size : w64} {W : List (GoString × GoString)} (hW : TableOk tok size W) {σ : KVState}
    (h : StW W σ) (hl : σ.log.length ≤ 2 ^ 62) {r : Nat} (hr : r ≤ σ.rev) {m : memberInfo} (hm : v3discovery.Reg tok σ r m) :
    (m.peerRegKey', m.peerURLsMap') ∈ W := by
  obtain ⟨v, hv, -, rfl⟩ := hm
  have hlaw := h.law hW hl
  rw [v3discovery.at_kvs_log hlaw.log hr] at hv
  have hlen := (kvLogOk_log hlaw.log).2.2.2
  exact (h.puts.stOk (by omega) r (by omega)).mem v hv

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The invariant of the KV `γk` written only from `W`, its changes at `γh`. -/
def kvTableInv (γk : KVNames) (γh : GName) (W : List (GoString × GoString)) : IProp GF :=
  inv kvShareN iprop(∃ σ : KVState, etcdKV γk σ ∗ monoListAuthOwn γh 1 σ.changes ∗ ⌜StW W σ⌝)

instance kvTableInv_persistent (γk : KVNames) (γh : GName) (W : List (GoString × GoString)) :
    Persistent (kvTableInv (GF := GF) γk γh W) := by
  unfold kvTableInv; infer_instance

/-- **The KV `γk` is written only from the table `W`** (persistent): its invariant, the server's, and a state it has been in. -/
def kvTable (γk : KVNames) (W : List (GoString × GoString)) : IProp GF :=
  iprop(∃ (γh : GName) (γr : ServerRaftNames) (σa : KVState), kvTableInv γk γh W ∗ kvInv γr γk ∗ kvPast γk σa ∗
    monoListLbOwn γh σa.changes ∗ ⌜StW W σa⌝)

instance kvTable_persistent (γk : KVNames) (W : List (GoString × GoString)) : Persistent (kvTable (GF := GF) γk W) := by
  unfold kvTable kvTableInv; infer_instance

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The clients' KV state is small. -/
theorem etcdKV_small (γr : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (σ : KVState) :
    ⊢ kvInv (GF := GF) γr γk -∗ etcdKV γk σ ={E}=∗ etcdKV γk σ ∗ ⌜σ.changes.length + 1 ≤ 2 ^ 62⌝ := by
  iintro #Hinv Hc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  ipureintro
  have hs := Hok.2.2.2.2.2.2.2.1
  have hne := List.length_pos_iff.2 Hok.2.2.2.2.2.1.1
  have h1 := kvModel_length_le γk L
  have h2 := (kvModel_extends γk L).length_le
  unfold kvLogSmall at hs
  rw [← Hag]
  simp only [kvStateOf, List.length_drop]
  omega

/-- **The invariant from the KV's start state.** -/
theorem kvTable_alloc (γr : ServerRaftNames) (γk : KVNames) (W : List (GoString × GoString)) (σ : KVState) (h : StW W σ) :
    ⊢ kvInv (GF := GF) γr γk -∗ etcdKV γk σ ={⊤}=∗ kvTable γk W := by
  iintro #Hkv Hσ
  imod (kvPast_now γr γk ⊤ (fun _ _ => CoPset.mem_full) σ) $$ Hkv Hσ with ⟨Hσ, #Hp⟩
  imod (mono_list_own_alloc (GF := GF) σ.changes) with ⟨%γh, Hh, #Hl⟩
  imod (inv_alloc kvShareN ⊤ (iprop(∃ σ : KVState, etcdKV γk σ ∗ monoListAuthOwn γh 1 σ.changes ∗ ⌜StW W σ⌝) : IProp GF)) $$ [Hσ Hh]
    with #Hi
  · inext; iexists σ; iframe Hσ Hh; ipureintro; exact h
  imodintro
  iunfold kvTable
  iexists γh, γr, σ
  iunfold kvTableInv
  iframe Hi Hkv Hp Hl
  ipureintro; exact h

/-- **A past state is one written from the table**, and small; and the KV's changes extend its. -/
theorem kvTable_past (γk : KVNames) (γh : GName) (γr : ServerRaftNames) (W : List (GoString × GoString)) (σ : KVState) :
    ⊢ kvTableInv (GF := GF) γk γh W -∗ kvInv γr γk -∗ kvPast γk σ ={⊤}=∗
      monoListLbOwn γh σ.changes ∗ ⌜StW W σ ∧ σ.log.length ≤ 2 ^ 62⌝ := by
  iintro #Hsh #Hkv #Hp
  iunfold kvTableInv at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ', Hσ, Hh, %Hst⟩
  imod (kvPast_leM γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ σ') $$ Hkv Hp Hσ with ⟨Hσ, %Hle⟩
  imod (etcdKV_small γr γk (⊤ \ ↑kvShareN) kvN_share_mask σ') $$ Hkv Hσ with ⟨Hσ, %Hsm⟩
  ihave #Hl := monoListLbOwn_get γh 1 σ'.changes $$ Hh
  imod Hcloses $$ [Hσ Hh] with -
  · inext; iexists σ'; iframe Hσ Hh; ipureintro; exact Hst
  imodintro
  isplitl []
  · iapply (monoListLbOwn_le σ.changes Hle.2.2) $$ Hl
  ipureintro
  refine ⟨Hst.past Hle.1 Hle.2.1 Hle.2.2, ?_⟩
  have := Hle.2.2.length_le
  simp only [KVState.log, List.length_cons]; omega

/-- **A state whose changes the invariant's list had is a past one.** -/
theorem kvTable_pastOf (γk : KVNames) (γh : GName) (γr : ServerRaftNames) (W : List (GoString × GoString)) (σa σ : KVState)
    (ha : StW W σa) (hσ : StW W σ) (hp : σa.changes <+: σ.changes) :
    ⊢ kvTableInv (GF := GF) γk γh W -∗ kvInv γr γk -∗ kvPast γk σa -∗ monoListLbOwn γh σ.changes ={⊤}=∗ kvPast γk σ := by
  iintro #Hsh #Hkv #Hpa #Hl
  iunfold kvTableInv at Hsh
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ', Hσ, Hh, %Hst⟩
  ihave %Hpre := mono_list_auth_lb_valid (GF := GF) γh 1 σ'.changes σ.changes $$ Hh Hl
  imod (kvPast_between γr γk (⊤ \ ↑kvShareN) kvN_share_mask σa σ σ' (hσ.comp.trans ha.comp.symm) hp
    (hσ.base.trans Hst.base.symm) Hpre.2) $$ Hkv Hpa Hσ with ⟨Hσ, #Hp⟩
  imod Hcloses $$ [Hσ Hh] with -
  · inext; iexists σ'; iframe Hσ Hh; ipureintro; exact Hst
  imodintro
  iexact Hp

/-- The read update: what it learns of the state read. -/
theorem kvTable_readAU (γk : KVNames) (γh : GName) (W : List (GoString × GoString)) (l0 : List (List mvcc.Change)) :
    ⊢ kvTableInv (GF := GF) γk γh W -∗ monoListLbOwn γh l0 -∗
      □ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ (monoListLbOwn γh σ.changes ∗ ⌜StW W σ ∧ l0 <+: σ.changes⌝) }> := by
  have Hm := kvClientN_mask
  have Hm2 : (↑kvShareN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := fun x h => Hm x (nclose_subseteq kvClientN "share" x h)
  iintro #Hsh #Hl0
  iunfold kvTableInv at Hsh
  iintro !>
  iauintro
  unfold atomic_acc
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hh, %Hst⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hcloses $$ [Hσ Hh] with -
    · inext; iexists σ; iframe Hσ Hh; ipureintro; exact Hst
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hmask with -
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ.changes l0 $$ Hh Hl0
    ihave #Hl := monoListLbOwn_get γh 1 σ.changes $$ Hh
    imod Hcloses $$ [Hσ Hh] with -
    · inext; iexists σ; iframe Hσ Hh; ipureintro; exact Hst
    imodintro
    iintro !>
    iframe Hl
    ipureintro; exact ⟨Hst, Hp.2⟩

/-- The update of a put of the table's pair. -/
theorem kvTable_putAU (γk : KVNames) (γh : GName) (W : List (GoString × GoString)) (l0 : List (List mvcc.Change))
    (k v : GoString) (hkv : (k, v) ∈ W) (Q : KVState → IProp GF) :
    ⊢ kvTableInv (GF := GF) γk γh W -∗ monoListLbOwn γh l0 -∗
      □ (∀ σ, monoListLbOwn γh (kvOpStep (.put (putKeyOp k v)) σ).changes ∗
        ⌜StW W (kvOpStep (.put (putKeyOp k v)) σ) ∧ l0 <+: (kvOpStep (.put (putKeyOp k v)) σ).changes⌝ -∗ Q σ) -∗
      □ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (kvOpStep (.put (putKeyOp k v)) σ) ∗ ⌜kvRoom σ⌝,
          COMM Q σ }> := by
  have Hm := kvClientN_mask
  have Hm2 : (↑kvShareN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := fun x h => Hm x (nclose_subseteq kvClientN "share" x h)
  iintro #Hsh #Hl0 #HQ
  iunfold kvTableInv at Hsh
  iintro !>
  iauintro
  unfold atomic_acc
  iinv Hsh with >Hs Hcloses
  icases Hs with ⟨%σ, Hσ, Hh, %Hst⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hmask with -
    imod Hcloses $$ [Hσ Hh] with -
    · inext; iexists σ; iframe Hσ Hh; ipureintro; exact Hst
    imodintro
    itrivial
  · iintro ⟨Hσ, -⟩
    imod Hmask with -
    obtain ⟨Hst', Hext⟩ := Hst.put hkv
    ihave %Hp := mono_list_auth_lb_valid (GF := GF) γh 1 σ.changes l0 $$ Hh Hl0
    imod (monoListAuthOwn_update (kvOpStep (.put (putKeyOp k v)) σ).changes Hext) $$ Hh with ⟨Hh, #Hl⟩
    imod Hcloses $$ [Hσ Hh] with -
    · inext; iexists (kvOpStep (.put (putKeyOp k v)) σ); iframe Hσ Hh; ipureintro; exact Hst'
    imodintro
    iapply HQ
    iframe Hl
    ipureintro; exact ⟨Hst', Hp.2.trans Hext⟩

/-! ## What the clients' specs take -/

/-- **The law of the data.** -/
theorem kvTable_law (γk : KVNames) (tok : GoString) (size : w64) (W : List (GoString × GoString)) (hW : TableOk tok size W) :
    kvTable (GF := GF) γk W ⊢ v3discovery.discLaw γk tok size := by
  iintro #H
  iunfold kvTable at H
  icases H with ⟨%γh, %γr, %σa, #Hsh, #Hkv, -, -, -⟩
  iunfold v3discovery.discLaw
  iintro !> %σ #Hp
  imod (kvTable_past γk γh γr W σ) $$ Hsh Hkv Hp with ⟨-, %h⟩
  imodintro
  ipureintro; exact h.1.law hW h.2

/-- **The registrations read are the table's**: of the members, each with its own text. -/
theorem kvTable_regs (γk : KVNames) (tok : GoString) (size : w64) (W : List (GoString × GoString)) (hW : TableOk tok size W)
    (c : Nat) (ms : List memberInfo) :
    ⊢ kvTable (GF := GF) γk W -∗ v3discovery.regsAt γk tok size c ms ={⊤}=∗ ⌜∀ m ∈ ms, (m.peerRegKey', m.peerURLsMap') ∈ W⌝ := by
  iintro #H #Hr
  iunfold kvTable at H
  icases H with ⟨%γh, %γr, %σa, #Hsh, #Hkv, -, -, -⟩
  iunfold v3discovery.regsAt at Hr
  icases Hr with ⟨%σ, #Hp, %hr⟩
  imod (kvTable_past γk γh γr W σ) $$ Hsh Hkv Hp with ⟨-, %h⟩
  imodintro
  ipureintro
  intro m hm
  exact h.1.reg hW h.2 hr.2.1 ((hr.2.2.2.2 m).1 hm)

/-- **The reads.** -/
theorem kvTable_reads (γk : KVNames) (W : List (GoString × GoString)) :
    kvTable (GF := GF) γk W ⊢ v3discovery.discReads γk := by
  iintro #H
  iunfold kvTable at H
  icases H with ⟨%γh, %γr, %σa, #Hsh, #Hkv, #Hpa, #Hla, %ha⟩
  iunfold v3discovery.discReads
  isplitl []
  · iexists σa; iexact Hpa
  iintro !> %σ #Hp
  imod (kvTable_past γk γh γr W σ) $$ Hsh Hkv Hp with ⟨#Hl, %h⟩
  imodintro
  iunfold v3discovery.discReadAU
  iexists (fun τ => iprop(monoListLbOwn γh τ.changes ∗ ⌜StW W τ ∧ σ.changes <+: τ.changes⌝))
  isplitl []
  · iapply (kvTable_readAU γk γh W σ.changes) $$ Hsh Hl
  iintro !> %τ ⟨#Hτ, %hτ⟩
  imod (kvTable_pastOf γk γh γr W σ τ h.1 hτ.1 hτ.2) $$ Hsh Hkv Hp Hτ with #Hpτ
  imodintro
  iframe Hpτ
  ipureintro
  have := hτ.2.length_le
  simp only [KVState.rev, h.1.comp, hτ.1.comp]; omega

/-- **A registration of the table.** -/
theorem kvTable_puts (γk : KVNames) (W : List (GoString × GoString)) (k v : GoString) (hkv : (k, v) ∈ W) :
    kvTable (GF := GF) γk W ⊢ v3discovery.discPuts γk k v := by
  iintro #H
  iunfold kvTable at H
  icases H with ⟨%γh, %γr, %σa, #Hsh, #Hkv, #Hpa, #Hla, %ha⟩
  unfold v3discovery.discPuts v3discovery.regPut
  iexists (fun σ => iprop(monoListLbOwn γh (kvOpStep (.put (putKeyOp k v)) σ).changes ∗
    ⌜StW W (kvOpStep (.put (putKeyOp k v)) σ) ∧ σa.changes <+: (kvOpStep (.put (putKeyOp k v)) σ).changes⌝))
  isplitl []
  · iapply (kvTable_putAU γk γh W σa.changes k v hkv _) $$ Hsh Hla
    iintro !> %σ H; iexact H
  iintro !> %σ ⟨#Hl, %h⟩
  iapply (kvTable_pastOf γk γh γr W σa _ ha h.1 h.2) $$ Hsh Hkv Hpa Hl

/-- **The size's write.** -/
theorem kvTable_sizeAU (γk : KVNames) (W : List (GoString × GoString)) (k v : GoString) (hkv : (k, v) ∈ W) :
    kvTable (GF := GF) γk W ⊢ □ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (kvOpStep (.put (putKeyOp k v)) σ) ∗ ⌜kvRoom σ⌝, COMM True }> := by
  iintro #H
  iunfold kvTable at H
  icases H with ⟨%γh, %γr, %σa, #Hsh, -, -, #Hla, -⟩
  iapply (kvTable_putAU γk γh W σa.changes k v hkv (fun _ => iprop(True))) $$ Hsh Hla
  iintro !> %σ -
  itrivial

end laws

end disc
end etcd_dist
end EtcdGrove
end Perennial
