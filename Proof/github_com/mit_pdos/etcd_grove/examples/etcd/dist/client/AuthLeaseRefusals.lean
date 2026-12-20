/-
**The dist authLease workload's refusals and cell facts** (F7 stage S5; what `RunAuthLease.wp_proof` hands
its checks): the dist ports of authlease's `akGrantedL_of_writeGrantG`, `refused_update` and `revokeLu_update`
(`Proof/.../examples/etcd/authlease/{Cell,Refusals}.lean`) over the view's grant `opGrantD` (the principal by
name, `userOk`) and the frozen set-up (`authHistFrozen` at `Lset`, its state `setupSt r`) in place of the
single-process `akAuthFixed`/`akTokSeen`; the set-up puts' offers at the view (`cell_setupAuD`); the cell read
now (`cell_seen_now`) and what a state the cell saw satisfies (`seenD_z`, `seenD_gone`, copied from
authlease's `run.lean`); the members' addresses from `leaseMember`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthCell
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseRefusalFacts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std Net go_etcd_io.etcd.server.v3.etcdserver client
open etcd_dist etcd_dist.authd etcd_authlease

section cell
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A write granted at the view after the frozen set-up is granted at `setupSt`** (the dist
`akGrantedL_of_writeGrantG`): the grant's prefix `L ⊒ L₀ ⊒ Lset` has the frozen history (`authHistFrozen_prefix`),
so its auth state is `Lset`'s; the principal `P` binds the header's user to one `who` may be bound to
(`hPw`: `userOk_some_akUser`, `userOk_none_akUser`). -/
theorem akGrantedL_of_writeGrantGD (γk : KVNames) (γz : GName) (hs : List auth.AuthState)
    (Lset L₀ : List EntryModel) (r : Nat) (P : Option GoString) (who : GoString) (rq : apply.IRRModel)
    (σ : KVState) (Em : CoPset) (hE : ↑authHistN ⊆ Em) (hpre : Lset <+: L₀)
    (hadm : admStates γk Lset = hs) (hst : kvAuth γk Lset = etcd_auth.setupSt r)
    (hPw : ∀ u, userOk P u → etcd_auth.akUser who u) :
    authHistFrozen (GF := GF) γk γz hs ⊢
      writeGrantG γk (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ ={Em}=∗
        ⌜akGrantedL who σ rq⌝ := by
  iintro #Hz Hw
  ihave Hw := writeGrantG_granted γk _ rq L₀ σ $$ Hw
  icases Hw with ⟨%hm, %L, %Hu, #Hlb, %Hp⟩
  obtain ⟨hL, hgr⟩ := Hp
  imod (authHistFrozen_prefix γk γz hs _ Em hE) $$ Hz Hlb with %Hpf
  imodintro
  ipureintro
  have h1 := admStates_prefix γk _ _ (hpre.trans hL)
  rw [hadm] at h1
  have heq : hs = admStates γk L :=
    h1.eq_of_length (Nat.le_antisymm h1.length_le Hpf.length_le)
  have hr : kvAuth γk L = etcd_auth.setupSt r :=
    (srvAuthAtLog_of_admStates γk Lset L (hadm.trans heq)).symm.trans hst
  exact ⟨r, hm, by rw [← hr]; exact hgr, hPw _ Hu⟩

/-- u's and v's principals bind to themselves or the empty user. -/
theorem userOk_some_akUser (w : GoString) (hw : w = go!"u" ∨ w = go!"v") :
    ∀ u, userOk (some w) u → etcd_auth.akUser w u := by
  intro u Hu
  unfold etcd_auth.akUser
  unfold userOk at Hu
  rcases Hu with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(Option.some.inj h).symm, hw⟩

/-- The anonymous principal binds to the empty user only. -/
theorem userOk_none_akUser (who : GoString) : ∀ u, userOk none u → etcd_auth.akUser who u := by
  intro u Hu
  unfold etcd_auth.akUser
  unfold userOk at Hu
  rcases Hu with h | h
  · exact Or.inl h
  · cases h

/-- **An operation's view grant checks the lease `L`** (the dist `opChecksLease`). -/
def opChecksLeaseD (γk : KVNames) (P : Option GoString) (op : KVOp) (L : w64) : Prop :=
  ∀ L₀ σ, opGrantD (GF := GF) γk P op L₀ σ ⊢
    ∃ rq : apply.IRRModel, ⌜∀ r (hm : apply.HeaderModel),
        leaseGrantedM (etcd_auth.setupSt r) (mvcc.leaseItemsOf σ.kvs) (apply.withHeader rq hm) →
          leaseOk (etcd_auth.setupSt r) ⟨hm.username, hm.authRevision⟩ (mvcc.leaseItemsOf σ.kvs) L⌝ ∗
      writeGrantG γk (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ

theorem opChecksLeaseD_put (γk : KVNames) (P : Option GoString) (o : OpFull) :
    opChecksLeaseD (GF := GF) γk P (.put o) o.leaseID := by
  intro L₀ σ
  iintro H
  iexists irrPut o
  isplitl []
  · ipureintro; exact fun r hm h => leaseGranted_put r _ o hm h
  iunfold opGrantD at H
  iexact H

theorem opChecksLeaseD_revoke (γk : KVNames) (P : Option GoString) (id : w64) :
    opChecksLeaseD (GF := GF) γk P (.leaseRevoke id) id := by
  intro L₀ σ
  iintro H
  iexists irrLeaseRevoke id
  isplitl []
  · ipureintro; exact fun r hm h => leaseGranted_revoke r _ id hm h
  iunfold opGrantD at H
  iexact H

theorem opChecksLeaseD_txn (γk : KVNames) (P : Option GoString) (k : GoString) (L : w64) :
    opChecksLeaseD (GF := GF) γk P (.txn (txnWireOf (leaseTxn k L))) L := by
  intro L₀ σ
  iintro H
  iunfold opGrantD at H
  icases H with ⟨%tw, %htw, H⟩
  iexists irrTxn tw
  isplitl []
  · ipureintro; exact fun r hm h => leaseGranted_txn r _ tw k L htw hm h
  iexact H

/-- **A write of `who`'s refused at every state the cell holds** (the dist `refused_update`): its grant
checks the lease `L`, held on `k` at those states, which `who` may not write. -/
theorem refused_updateD (γk : KVNames) (γc : CellNames) (γz : GName) (hs : List auth.AuthState)
    (Lset L₀ : List EntryModel) (r : Nat) (P : Option GoString) (who : GoString) (op : KVOp) (k : GoString)
    (L : w64) (pre : List w64) (ps0 : List Nat) (Q : KVState → IProp GF)
    (hpre : Lset <+: L₀) (hadm : admStates γk Lset = hs)
    (hst : kvAuth γk Lset = etcd_auth.setupSt r)
    (hop : opChecksLeaseD (GF := GF) γk P op L) (hPw : ∀ u, userOk P u → etcd_auth.akUser who u)
    (hcell : ∀ σ ids ps gs d, CellOk σ ids ps gs d → pre <+: ids → ps0.length ≤ ps.length → L ∈ σ.leases.ids →
      leaseOf k σ.kvs = some L ∧ L ≠ W64 0)
    (hw2 : who = go!"anon" ∨ who = go!"bad" ∨ who = go!"v" ∨ (who = go!"u" ∧ ¬ etcd_auth.inRangeK k))
    (hskip : ∀ σ : KVState, L ∉ σ.leases.ids → kvOpStep op σ = σ) :
    cellInv γk γc ∗ monoListLbOwn γc.ids pre ∗ monoListLbOwn γc.ps ps0 ∗ authHistFrozen γk γz hs ⊢
      writeAuD γk P op L₀ (orMissing L Q) := by
  iintro ⟨#Hinv, #Hi0, #Hp0, #Hz⟩
  ihave #Hau := cell_refusedLeaseAu γk γc op (opGrantD γk P op L₀) Q L hskip $$ []
  · isplitl []
    · iexact Hinv
    iintro !> %σ %ids %ps %gs %d %HS %hlive Hids Ha HG
    ihave %Hpre := ids_of_lb γc ids pre $$ Hids Hi0
    iunfold cellAuth at Ha
    icases Ha with ⟨Hp, -, -, -⟩
    ihave %Hps := len_of_lb γc ps ps0 $$ Hp Hp0
    obtain ⟨hk, hL⟩ := hcell σ ids ps gs d HS Hpre Hps hlive
    ihave HG := hop L₀ σ $$ HG
    icases HG with ⟨%rq, %hrq, HG⟩
    imod (akGrantedL_of_writeGrantGD γk γz hs Lset L₀ r P who rq σ cellM authHistN_cellM hpre hadm hst hPw)
      $$ Hz HG with %Hg
    exact absurd Hg (not_akGrantedL_lease who σ rq k L hk hL hw2 hrq)
  iunfold writeAuD
  imodintro
  iexact Hau

/-- **A revocation of `Lu` by `who`** (v, or the anonymous client) **under the cell** (the dist
`revokeLu_update`): refuted while `a/lease` holds `Lu`, a no-op if the lease is already absent. -/
theorem revokeLu_updateD (γk : KVNames) (γc : CellNames) (γz : GName) (hs : List auth.AuthState)
    (Lset L₀ : List EntryModel) (r : Nat) (P : Option GoString) (who : GoString) (Lz Lu : w64)
    (ps0 : List Nat) (h3 : 3 ≤ ps0.length)
    (hLu : Lu ≠ W64 0) (hpre : Lset <+: L₀) (hadm : admStates γk Lset = hs)
    (hst : kvAuth γk Lset = etcd_auth.setupSt r)
    (hPw : ∀ u, userOk P u → etcd_auth.akUser who u)
    (hwho : who = go!"anon" ∨ who = go!"bad" ∨ who = go!"v") :
    cellInv γk γc ∗ monoListLbOwn γc.ids [Lz, Lu] ∗ monoListLbOwn γc.ps ps0 ∗ authHistFrozen γk γz hs ⊢
      writeAuD (GF := GF) γk P (.leaseRevoke Lu) L₀ (orMissing Lu (revoked γc)) := by
  iintro ⟨#Hinv, #Hi0, #Hp0, #Hz⟩
  ihave #Hau := cell_revokeLuAu γk γc Lz Lu ps0 h3 (opGrantD γk P (.leaseRevoke Lu) L₀) $$ []
  · iframe Hinv Hi0 Hp0
    iintro !> %σ %ha HG
    iunfold opGrantD at HG
    imod (akGrantedL_of_writeGrantGD γk γz hs Lset L₀ r P who (irrLeaseRevoke Lu) σ cellM authHistN_cellM
      hpre hadm hst hPw) $$ Hz HG with %Hg
    exact absurd Hg (not_akGrantedL_lease _ σ _ aK Lu ha hLu
      (by rcases hwho with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
      (fun r hm h => leaseGranted_revoke r _ Lu hm h))
  iunfold writeAuD
  imodintro
  iexact Hau

/-- **The set-up puts' offers at the view** (`cell_setupAu` with the view's grant). -/
theorem cell_setupAuD (γk : KVNames) (γc : CellNames) (L₀ : List EntryModel) :
    cellInv (GF := GF) γk γc ⊢ □ ∀ k : GoString, ⌜k ∈ etcd_auth.setupKeys⌝ -∗
      writeAuD γk none (.put (putWireOf (opPutModel k go!"setup" []))) L₀ (fun _ => iprop(True)) := by
  iintro #Hinv
  imodintro
  iintro %k %hk
  obtain ⟨hx, hz, ha, ht⟩ := setupKeys_other k hk
  rw [show putWireOf (opPutModel k go!"setup" []) = client.putKeyOp k go!"setup" from rfl]
  ihave #Hau := cell_writeAu (hop := etcd_auth.opOnce_put _) γk γc (.put (client.putKeyOp k go!"setup"))
    (opGrantD γk none (.put (client.putKeyOp k go!"setup")) L₀) (fun _ => iprop(True)) $$ [Hinv]
  · isplitl []
    · iexact Hinv
    iintro !> %σ %ids %ps %gs %d %HS Hids Ha -
    imodintro
    iexists ps, gs, d
    iframe Hids Ha
    ipureintro; exact cellOk_put0 HS k go!"setup" hx hz ha ht
  iunfold writeAuD
  imodintro
  iexact Hau

/-- **The cell read now**: a state it holds, seen past the reader's `ps1`. -/
theorem cell_seen_now (γk : KVNames) (γc : CellNames) (ps1 : List Nat) (E : CoPset) (hE : ↑cellN ⊆ E) :
    cellInv (GF := GF) γk γc ∗ monoListLbOwn γc.ps ps1 ={E}=∗ ∃ σ : KVState, cellSeen γc ps1 0 σ := by
  iintro ⟨#Hinv, #Hp1⟩
  iunfold cellInv at Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %ids, %ps, %gs, %d, Hσ, Hids, Ha, Hv, Hal, %HS⟩
  iunfold cellAuth at Ha
  icases Ha with ⟨Hp, Hg, Hd, Hdo⟩
  ihave #Hidl := monoListLbOwn_get γc.ids _ ids $$ Hids
  ihave #Hpl := monoListLbOwn_get γc.ps 1 ps $$ Hp
  ihave %Hpp := mono_list_auth_lb_valid γc.ps 1 ps ps1 $$ Hp Hp1
  ihave #Hgl := monoListLbOwn_get γc.gs 1 gs $$ Hg
  ihave #Hdl := monoNatLbOwn_get γc.d 1 d $$ Hd
  ihave #Hvl := monoNatLbOwn_get γc.v 1 σ.rev $$ Hv
  imod Hclose $$ [Hσ Hids Hp Hg Hd Hdo Hv Hal] with -
  · inext; iexists σ, ids, ps, gs, d; iframe Hσ Hids Hv Hal
    isplitl [Hp Hg Hd Hdo]
    · iunfold cellAuth; iframe Hp Hg Hd Hdo
    · ipureintro; exact HS
  imodintro
  iexists σ
  iunfold cellSeen
  iexists ids, ps, gs, d
  iframe Hidl Hpl Hgl Hdl Hvl
  ipureintro; exact ⟨HS.1, Hpp.2, Nat.zero_le _⟩

/-- **A state the cell saw after root's attachment keeps `z/lease` exactly while `Lz` lives** (authlease's `seen_z`). -/
theorem seenD_z (γc : CellNames) (ps1 : List Nat) (d1 : Nat) (σ : KVState) (lz : w64) (h1 : 1 ≤ ps1.length) :
    cellSeen (GF := GF) γc ps1 d1 σ ∗ monoListLbOwn γc.ids [lz] ⊢ ⌜Attached σ zK lz⌝ := by
  iintro ⟨H, #Hl⟩
  iunfold cellSeen at H
  icases H with ⟨%ids, %ps, %gs, %d, %h, #Hil, -⟩
  ihave %Hc := mono_list_lb_valid γc.ids ids [lz] $$ Hil Hl
  ipureintro
  obtain ⟨hok, hps, -⟩ := h
  have hp1 : 1 ≤ ps.length := Nat.le_trans h1 hps.length_le
  have hz := hok.1.z_key hp1
  have hi1 := hok.1.ps_ids.2.1 hp1
  have hl : lzOf ids = lz := by
    rcases Hc with ⟨t, ht⟩ | ⟨t, ht⟩
    · cases ids with
      | nil => simp at hi1
      | cons a r => simp at ht; simp [lzOf, ht.1]
    · subst ht; simp [lzOf]
  exact hl ▸ hz

/-- **A state the cell saw after u's revocation has neither `a/lease` nor `a/txn`** (authlease's
`seen_gone`). -/
theorem seenD_gone (γc : CellNames) (ps1 : List Nat) (σ : KVState) :
    cellSeen (GF := GF) γc ps1 1 σ ⊢ ⌜mvcc.findKey aK σ.kvs = none ∧ mvcc.findKey tK σ.kvs = none⌝ := by
  iintro H
  iunfold cellSeen at H
  icases H with ⟨%ids, %ps, %gs, %d, %h, -⟩
  ipureintro
  obtain ⟨hok, -, hd⟩ := h
  exact hok.1.gone (by have := hok.1.d_le; omega)

end cell

section members
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A lease member's endpoint serves a member of the view. -/
theorem leaseMember_member [π : NetProtoGS] (Γ : DistView) (a : GoString) (ha : Γ.auth = true) :
    leaseMember (Gg := hG.goose_globalGS) Γ a ⊢ ∃ mid : w64, etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid := by
  iintro H
  iunfold leaseMember at H
  icases H with ⟨-, %mid, Ha, -⟩
  iexists mid
  iapply callerAddrAt_authOn a Γ mid ha $$ Ha

/-- The endpoints of lease members are members of the view. -/
theorem membersAt_of_leaseMembers [π : NetProtoGS] (Γ : DistView) (addrs : List GoString) (ha : Γ.auth = true) :
    ([∗list] a ∈ addrs, leaseMember (Gg := hG.goose_globalGS) Γ a) ⊢
      membersAt (Gg := hG.goose_globalGS) addrs Γ := by
  iintro H
  iunfold membersAt
  iapply (BigSepL.bigSepL_mono (fun {_ a} _ => ?_)) $$ H
  iintro Hm
  iunfold leaseMember at Hm
  icases Hm with ⟨-, %mid, Ha, -⟩
  iexists mid
  iexact Ha

/-- The endpoints of lease members are valid addresses. -/
theorem addrOk_of_leaseMembers [π : NetProtoGS] (Γ : DistView) :
    ∀ addrs : List GoString, ([∗list] a ∈ addrs, leaseMember (Gg := hG.goose_globalGS) Γ a) ⊢
      ⌜∀ a ∈ addrs, Net.addrOk a = true⌝
  | [] => by iintro -; ipureintro; simp
  | a :: L => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, H⟩
    iunfold leaseMember at Ha
    icases Ha with ⟨%h1, -⟩
    ihave %h2 := addrOk_of_leaseMembers Γ L $$ H
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

end members

end etcd_dist_client
end EtcdGrove
end Perennial
