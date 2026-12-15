/- Connect the persistent history and the generation's publication bound
to the actual store. The local cap belongs to a committed requested log.
Canonical history positions therefore agree across all generations. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthStableHist
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyPublished

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.authon
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

theorem floorIdx_eq (k : KVNames) (L M : List EntryModel) (i : Nat)
    (hc : L <+: M ∨ M <+: L) (hi : (srvHist k M)[i]? = some (kvAuth k L)) :
    i = floorIdx k L := by
  rcases hc with h | h
  · exact srvHist_idx_last k L M (srvHist_prefix k h) i hi
  · exact srvHist_idx_last k L L (List.prefix_refl _) i
      (prefix_getElem?_some (srvHist_prefix k h) hi)

variable [sem : go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions]

theorem memberLocal_lookup_mask (k : KVNames) (E : apply.AEnv GF) (r : ReadNames) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hc : uint.Z r.kv.c0 ≤ uint.Z r.raft.ai0)
    (hk : kvCongr r.kv k) (hr : r.raft.raft.log = k.rlog) (i : Nat) (st : auth.AuthState)
    (E' : CoPset) (hE : authTieReadMask ⊆ E') :
    srvRaftLogInv r.raft ∗ authHistTie E r ∗ auth.authStateAt γa i st ⊢
      |={E'}=> ∃ L, monoListLbOwn k.rlog L ∗ ⌜(srvHist k L)[i]? = some st⌝ := by
  obtain ⟨hE0, -, -, hE3, hE4⟩ := authTieReadMask_sub E' hE
  unfold authHistTie
  rw [hM]
  iintro ⟨#Hrl, ⟨⟨%stl, %R, #Hinv⟩, #Htinv⟩, #Hi⟩
  imod auth.authStateAt_capped stl R γa i st E' hE4 $$ [Hinv Hi]
    with ⟨%C, #HC, %hC⟩
  · iframe Hinv Hi
  iinv Htinv with Hti Hclose
  icases Hti with ⟨%A, >#HA, >Hcap⟩
  ihave %hp := capAuth_lb_prefixW γa _ C $$ Hcap HC
  imod Hclose $$ [Hcap] with -
  · inext; iexists A; iframe HA; iexact Hcap
  imod srvReqLogLb_of_rlogLb r.raft E' hE0 A $$ Hrl HA
    with ⟨%L, #HL, %heq⟩
  imodintro; iexists L
  isplitr
  · iunfold srvReqLogLb at HL; rw [← hr]; iexact HL
  ipureintro
  unfold srvHist
  rw [← admStates_kvCongr hk L, ← admStates_eqv r.raft r.kv A L heq hc]
  exact prefix_getElem?_some hp hC

theorem memberLocal_lookup (k : KVNames) (E : apply.AEnv GF) (r : ReadNames) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (hc : uint.Z r.kv.c0 ≤ uint.Z r.raft.ai0)
    (hk : kvCongr r.kv k) (hr : r.raft.raft.log = k.rlog) (i : Nat) (st : auth.AuthState) :
    srvRaftLogInv r.raft ∗ authHistTie E r ∗ auth.authStateAt γa i st ⊢
      |={⊤}=> ∃ L, monoListLbOwn k.rlog L ∗ ⌜(srvHist k L)[i]? = some st⌝ :=
  memberLocal_lookup_mask k E r γa hM hc hk hr i st ⊤ (fun _ _ => CoPset.mem_full)

/-- A verdict in this store gives a verdict at the same history position for
the client, including when the store has since been replaced. -/
theorem stableHist_transfer_mask (γ : auth.AuthNames) (k : KVNames) (E : apply.AEnv GF)
    (r : ReadNames) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (hc : uint.Z r.kv.c0 ≤ uint.Z r.raft.ai0)
    (hk : kvCongr r.kv k) (hr : r.raft.raft.log = k.rlog) (i : Nat) (st : auth.AuthState)
    (E' : CoPset) (hE : authTieReadMask ⊆ E') :
    stableHist γ k ∗ srvRaftLogInv r.raft ∗ authHistTie E r ∗ auth.authStateAt γa i st ⊢
      |={E'}=> auth.authStateAt γ i st := by
  have hE3 := (authTieReadMask_sub E' hE).2.2.2.1
  iintro ⟨#Hs, #Hrl, #Htie, #Hi⟩
  imod memberLocal_lookup_mask k E r γa hM hc hk hr i st E' hE $$ [Hrl Htie Hi] with ⟨%L, #HL, %hL⟩
  · iframe Hrl Htie Hi
  imod stableHist_extend γ k L E' hE3 $$ [Hs HL] with #Hh
  · iframe Hs HL
  ihave %hp := auth.authStateAt_permKeysOk γa i st $$ Hi
  imodintro
  iunfold auth.authStateAt
  isplitr
  · iapply monoListIdxOwn_get i st hL $$ Hh
  ipureintro; exact hp

theorem stableHist_transfer (γ : auth.AuthNames) (k : KVNames) (E : apply.AEnv GF)
    (r : ReadNames) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (hc : uint.Z r.kv.c0 ≤ uint.Z r.raft.ai0)
    (hk : kvCongr r.kv k) (hr : r.raft.raft.log = k.rlog) (i : Nat) (st : auth.AuthState) :
    stableHist γ k ∗ srvRaftLogInv r.raft ∗ authHistTie E r ∗ auth.authStateAt γa i st ⊢
      |={⊤}=> auth.authStateAt γ i st :=
  stableHist_transfer_mask γ k E r γa hM hc hk hr i st ⊤ (fun _ _ => CoPset.mem_full)

/-- Activate the generation using the result of its actual ReadyNotify. -/
theorem memberFloor_ready (γ : auth.AuthNames) (k : KVNames) (E : apply.AEnv GF)
    (ρ : ReqNames) (γa : auth.AuthNames) (hM : E.authMode = .on γa) (hau : ρ.kv.au = true)
    (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0)
    (hk : kvCongr ρ.kv k) (hr : ρ.raft.raft.log = k.rlog) (H : List EntryModel) :
    floorStart γ k H ∗ notCrashed ∗ srvRaftLogInv ρ.raft ∗ authHistTie E ρ.rd ∗
      readyPublished E ρ H ⊢ |={⊤}=> notCrashed ∗ floorLive γ k γa := by
  iintro ⟨Hs, Hnc, #Hrl, #Htie, #Hrd⟩
  imod readyPublished_auth E ρ H hau hc $$ [Hrl Hrd] with ⟨%L, %hHL, #HL, #Hpub⟩
  · iframe Hrl Hrd
  iunfold authPubAt at Hpub
  rw [hM]
  icases Hpub with ⟨%i, #Hlb, #Hi⟩
  imod memberLocal_lookup k E ρ.rd γa hM hc hk hr i _ $$ [Hrl Htie Hi] with ⟨%M, #HM, %hM'⟩
  · iframe Hrl Htie Hi
  iunfold srvReqLogLb at HL
  rw [hr]
  ihave %hcmp := mono_list_lb_valid k.rlog L M $$ HL HM
  rw [kvAuth_kvCongr hk L] at hM'
  have hi := floorIdx_eq k L M i hcmp hM'
  subst i
  iapply memberFloor_start γ k H L γa hHL
  iframe Hs Hnc Hlb

theorem memberLocal_published_mask (E : apply.AEnv GF) (r : ReadNames) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (i : Nat)
    (E' : CoPset) (hE : authTieReadMask ⊆ E') :
    authHistTie E r ∗ auth.authPubLb γa i ⊢
      |={E'}=> ∃ (p : Nat) (st : auth.AuthState), ⌜i ≤ p⌝ ∗ auth.authPubLb γa p ∗ auth.authStateAt γa p st := by
  have hE4 := (authTieReadMask_sub E' hE).2.2.2.2
  unfold authHistTie
  rw [hM]
  iintro ⟨⟨⟨%stl, %R, #Hinv⟩, -⟩, #Hi⟩
  iunfold auth.authInv at Hinv
  icases Hinv with ⟨-, #Hrev, -⟩
  iinv Hrev with H Hclose
  iunfold auth.revInv at H
  icases H with ⟨%v, Hv, Hj, Hc, >Hf⟩
  iunfold auth.revFresh at Hf
  icases Hf with ⟨%p, Hq, ⟨%st, #Hst⟩, Hrest⟩
  ihave %hle := auth.authPubQ_lb_le γa _ p i $$ [Hq Hi]
  · iframe Hq Hi
  icases auth.authPubQ_lb γa _ p $$ Hq with ⟨Hq, #Hlb⟩
  imod Hclose $$ [Hv Hj Hc Hq Hrest] with -
  · iunfold auth.revInv; iexists v; iframe Hv Hj Hc
    inext; iunfold auth.revFresh; iexists p; iframe Hq Hrest
    iexists st; iexact Hst
  imodintro; iexists p, st; iframe Hlb Hst; ipureintro; exact hle

theorem memberLocal_published (E : apply.AEnv GF) (r : ReadNames) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) (i : Nat) :
    authHistTie E r ∗ auth.authPubLb γa i ⊢
      |={⊤}=> ∃ (p : Nat) (st : auth.AuthState), ⌜i ≤ p⌝ ∗ auth.authPubLb γa p ∗ auth.authStateAt γa p st :=
  memberLocal_published_mask E r γa hM i ⊤ (fun _ _ => CoPset.mem_full)


/-- Transfer a read's bound to the stable counter. The store's revision
invariant supplies a published state at least as recent as the read.
Its position identifies the log prefix to retain for the next restart. -/
theorem memberFloor_publish_mask (γ : auth.AuthNames) (k : KVNames) (E : apply.AEnv GF)
    (r : ReadNames) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (hc : uint.Z r.kv.c0 ≤ uint.Z r.raft.ai0)
    (hk : kvCongr r.kv k) (hr : r.raft.raft.log = k.rlog) (i : Nat)
    (E' : CoPset) (hE : authTieReadMask ⊆ E') :
    floorLive γ k γa ∗ notCrashed ∗ srvRaftLogInv r.raft ∗ authHistTie E r ∗ auth.authPubLb γa i ⊢
      |={E'}=> notCrashed ∗ auth.authPubLb γ i := by
  have hE3 := (authTieReadMask_sub E' hE).2.2.2.1
  iintro ⟨#Hlive, Hnc, #Hrl, #Htie, #Hlb⟩
  by_cases hi : i = 0
  · subst i
    imod monoNatLbOwn_0 (GF := GF) γ.pub with #Hlb'
    imodintro; iframe Hnc; iunfold auth.authPubLb; iexact Hlb'
  imod memberLocal_published_mask E r γa hM i E' hE $$ [Htie Hlb] with ⟨%p, %st, %hle, #Hp, #Hst⟩
  · iframe Htie Hlb
  imod memberLocal_lookup_mask k E r γa hM hc hk hr p st E' hE $$ [Hrl Htie Hst] with ⟨%M, #HM, %hidx⟩
  · iframe Hrl Htie Hst
  obtain ⟨L, hLM, hL⟩ := srvHist_idx_prefix k M p st hidx (by omega)
  have hlen := (List.getElem?_eq_some_iff.mp hidx).1
  have h : floorIdx k L = p := by unfold floorIdx; rw [hL, List.length_take]; omega
  imod memberFloor_read_mask γ k γa L E' hE3 $$ [Hnc] with ⟨Hnc, #Hbound⟩
  · iframe Hlive Hnc
    isplitr
    · iapply monoListLbOwn_le _ hLM $$ HM
    rw [h]; iexact Hp
  rw [h]
  imodintro; iframe Hnc
  iapply auth.authPubLb_le γ i hle $$ Hbound

theorem memberFloor_publish (γ : auth.AuthNames) (k : KVNames) (E : apply.AEnv GF)
    (r : ReadNames) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (hc : uint.Z r.kv.c0 ≤ uint.Z r.raft.ai0)
    (hk : kvCongr r.kv k) (hr : r.raft.raft.log = k.rlog) (i : Nat) :
    floorLive γ k γa ∗ notCrashed ∗ srvRaftLogInv r.raft ∗ authHistTie E r ∗ auth.authPubLb γa i ⊢
      |={⊤}=> notCrashed ∗ auth.authPubLb γ i :=
  memberFloor_publish_mask γ k E r γa hM hc hk hr i ⊤ (fun _ _ => CoPset.mem_full)

end Perennial.EtcdGrove.etcd_dist.authon
