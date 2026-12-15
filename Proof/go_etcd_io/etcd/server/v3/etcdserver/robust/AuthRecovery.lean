/- Restart the auth store at a committed prefix, including its admin entries. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapAuthRecover
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.ImageClass

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section ghost
open auth
variable [GooseExts] {GF : BundledGFunctors} [AllG GF]

/-- Advance the fresh member's history and its cap together before dividing ownership
between the constructor, the store and the backend lock. Publication starts at zero
because readers of this incarnation have yet to see the recovered state. -/
theorem auth.authBoot_givenHist (γa : AuthNames) (hs : List AuthState) (st : AuthState)
    (hp : [bootState, bump bootState] <+: hs) (hl : hs.getLast? = some st)
    (hk : ∀ x ∈ hs, permKeysOk x) :
    authBootFresh (GF := GF) γa ⊢ |==> (
      authOwn (.on γa) hs ∗ authStoreInit γa hs st ∗
      authLockI (.on γa) st ∗ capAuth γa hs ∗
      (∃ γ0 : AuthBkNames, ghostVar γa.bk 1 γ0) ∗ authSucc γa ∗
      authPubQ γa (1 : Qp).half 0) := by
  unfold authBootFresh
  iintro ⟨Hh, Hc, Hp, He, Hk, Hcap, Hbk, Hsucc, Hrt⟩
  imod (monoListAuthOwn_update (γ := γa.hist) (l := [bootState]) hs
    ((List.prefix_append [bootState] [bump bootState]).trans hp)) $$ Hh with ⟨Hh, -⟩
  imod (ghostVar_update st γa.cur bootState) $$ Hc with Hc
  imod capAuth_update γa hs hp $$ Hcap with Hcap
  icases (authHist_full γa hs).1 $$ Hh with ⟨Hh, Hq⟩
  icases (ghostVar_split_half γa.cur 1 st).1 $$ Hc with ⟨Hc1, Hc2⟩
  icases capAuth_lb γa hs $$ Hcap with ⟨Hcap, #Hcl⟩
  ihave HF : authOwnF (.on γa) hs $$ [Hh Hc1]
  · simp only [authOwnF, authHist, authCurHalf]
    isplitl [Hh]
    · iframe Hh; ipureintro; exact hk
    iexists st; iframe Hc1; ipureintro; exact hl
  icases authOwnF_lockI_split (.on γa) hs st hl $$ HF with ⟨Hown, HI⟩
  icases authPubAuth_halves γa 0 $$ Hp with ⟨Hp, Hp'⟩
  imodintro
  iunfold authSucc
  iframe Hown HI Hcap Hbk Hsucc Hp'
  iunfold authStoreInit
  iunfold authCurHalf
  iframe Hc2 Hp Hq Hrt Hcl
  isplitl [He]
  · iexists false; iframe He
  iexists ((null : Loc), 0); iframe Hk

end ghost

section restart
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem restartNames_kvAuth {ρ ρ' : ReqNames} (h : restartNames ρ ρ') (A : List EntryModel) :
    kvAuth ρ'.rd.kv A = kvAuth ρ.rd.kv A := by
  obtain ⟨-, h2, h3, h4, -⟩ := h.2.1
  unfold kvAuth kvFold
  rw [h2, h3, h4]

/-- The constructor sees the recovered state even after the lessor rewrites its bucket. -/
theorem restart_authBucketsAt {ρ ρ' : ReqNames} {b : List EntryM} {i : w64}
    {A : List EntryModel} {D : backend.Data} (h : restartNames ρ ρ')
    (himg : imageRestAtG ρ.rd.kv b i A D) (d : mvcc.KBReal) :
    authBucketsAt (kvAuth ρ'.rd.kv A)
      ((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅)) := by
  rw [restartNames_kvAuth h]
  exact authBucketsAt_congr _ _ (backend.rbData d.P D)
    (fun n hn => by rcases hn with rfl | rfl | rfl <;> rw [GMap.lookup_insert_ne _ _ (by decide)])
    (authBucketsAt_rbData d D _ (imageRestAtG_authAt himg))

/-- At the guarded restart the KV invariant and Raft log already supply both
history bounds needed by the constructor. The backend image uses the previous
incarnation's names and the constructor uses the new names. -/
theorem restart_authInputs {ρ ρ' : ReqNames} {b : List EntryM} {i : w64}
    {A : List EntryModel} {D : backend.Data} (h : restartNames ρ ρ')
    (himg : imageRestAtG ρ.rd.kv b i A D) (d : mvcc.KBReal) :
    ⊢ kvInv (GF := GF) ρ'.rd.raft ρ'.rd.kv -∗ srvRaftLogInv ρ'.rd.raft -∗
      srvRLogLb ρ'.rd.raft A ={⊤}=∗
      ⌜A.length < 2 ^ 61 ∧ plainLogOn ρ'.rd.kv.lm A ∧
        authBucketsAt (kvAuth ρ'.rd.kv A)
          ((backend.rbData d.P D).insert go!"lease" ((D.lookup go!"lease").getD ∅))⌝ := by
  iintro #Hkv #Hr #HA
  imod kv_log_plainOn ρ'.rd.raft ρ'.rd.kv A $$ Hkv Hr HA with %Hplain
  iunfold srvRaftLogInv at Hr
  icases Hr with ⟨-, #Hcl, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, #Hfits, -⟩
  iunfold srvRLogLb at HA
  icases HA with ⟨#Hlog, -⟩
  ihave %Hlen := (letI := srvStor (GF := GF) ρ'.rd.raft.raft
    isCommittedLogLb_small ρ'.rd.raft.raft.cl srvClusterN _) $$ [Hfits Hlog]
  · iframe Hfits Hlog
  imodintro
  ipureintro
  refine ⟨?_, Hplain, restart_authBucketsAt h himg d⟩
  simp only [srvLE, List.length_map, List.length_append] at Hlen
  omega

/-- Initialize the constructor and admin resources at the image's committed prefix.
The prefix length pays for earlier admin entries as the base of the revision bound.
No receipts from the crashed incarnation are needed. -/
theorem authBoot_restart (γa : auth.AuthNames) (γk : KVNames) (A : List EntryModel)
    (hlen : A.length < 2 ^ 61) (hp : plainLogOn γk.lm A) :
    auth.authBootFresh (GF := GF) γa ⊢ |==> (
      ⌜(srvHist γk A).getLast? = some (kvAuth γk A) ∧
        auth.permsFit (kvAuth γk A) ∧
        (∃ s ∈ srvHist γk A, s.users = ∅) ∧ (kvAuth γk A).revision ≠ 0⌝ ∗
      auth.authOwn (.on γa) (srvHist γk A) ∗
      auth.authStoreInit γa (srvHist γk A) (kvAuth γk A) ∗
      auth.authLockI (.on γa) (kvAuth γk A) ∗ auth.capAuth γa (srvHist γk A) ∗
      (∀ _h : (kvAuth γk A).revision = 0,
        auth.capNext (.on γa) (srvHist γk A) (auth.bump (kvAuth γk A))) ∗
      (∃ γ0 : auth.AuthBkNames, ghostVar γa.bk 1 γ0) ∗ auth.authSucc γa ∗
      auth.authPubQ γa (1 : Qp).half 0 ∗ auth.authFuel (srvHist γk A)) := by
  obtain ⟨hk, hfit, hsmall, hrev⟩ := srvHist_wf γk A hlen hp
  have hpre := srvHist_prefix γk [] A List.nil_prefix
  rw [srvHist_nil] at hpre
  have hl := srvHist_last γk A
  have hn := Nat.ne_of_gt (srvAuthAtLog_rev_pos γk A)
  iintro Hboot
  imod auth.authBoot_givenHist γa _ _ hpre hl hk $$ Hboot with
    ⟨Hown, Hcur, HI, Hcap, Hbk, Hsucc, Hpub⟩
  imod (receipt_zero (GF := GF)) with Hzero
  imodintro
  iframe Hown Hcur HI Hcap Hbk Hsucc Hpub
  isplitr
  · ipureintro
    exact ⟨hl, hfit, ⟨auth.bootState, List.mem_cons_self, rfl⟩, hn⟩
  isplitr
  · iintro %hz
    exact (hn hz).elim
  iunfold auth.authFuel
  iexists 0
  iframe Hzero
  ipureintro
  refine auth.fuelOk_of_base _ 0 A.length (Nat.le_of_lt hlen) ?_
  intro x hx
  rw [hl] at hx
  cases hx
  exact ⟨by omega, hsmall⟩

/-- Tie the recovered cap to the same committed lower bound as the backend image. -/
theorem authHistTie_alloc_restart (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (stl : Loc) (A : List EntryModel) (Eu : CoPset) (hm : E.authMode = .on γa) :
    ⊢ auth.capAuth (GF := GF) γa (srvHist γr.kv A) -∗
      (∃ R : IProp GF, auth.authInv stl R (.on γa)) -∗
      srvRLogLb γr.raft A ={Eu}=∗ authHistTie E γr := by
  unfold authHistTie
  rw [hm]
  iintro Hcap ⟨%R, #Hinv⟩ #Hlb
  imod inv_alloc authTieN Eu (iprop(∃ L : List EntryModel, srvRLogLb γr.raft L ∗
    auth.capAuth γa (srvHist γr.kv L))) $$ [Hcap] with #Ht
  · inext; iexists A; iframe Hlb Hcap
  imodintro
  isplitl []
  · iexists stl, R; iexact Hinv
  simp only [srvHist]
  iexact Ht

/-- Record publication of the image state at its stored index, including admin entries. -/
theorem appliedPubM_restartAt (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (i : w64)
    (hai : γr.raft.ai0 = W64 0) (hi : uint.Z i = A.length) :
    srvRLogLb (GF := GF) γr.raft A ⊢
      authPubAt E.authMode (kvAuth γr.kv A) -∗ appliedPubM E γr i := by
  iintro #HL #Hp
  unfold appliedPubM
  iexists A
  iframe HL
  isplitr
  · ipureintro; rw [hai, hi]; word
  rw [← kvRaftOfOn_claimMaskFrom_fst _ _ (W64 0) A _ _ rfl]
  iExactEq Hp; rfl

end restart
end Perennial.EtcdGrove
