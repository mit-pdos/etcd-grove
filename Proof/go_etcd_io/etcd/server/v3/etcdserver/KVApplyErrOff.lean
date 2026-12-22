/-
**A KV write's apply error at an auth-off member is no auth store's** (hServe G3′, 2026-12-12, ledger
of that date): `appliedErrM_kvApplyErrAt`, which `Put`, `DeleteRange` and `Txn` use to state
`kvApplyErrAt ρ.kv.au err` in their applied-error arms. At the setting `false` the KV invariant keeps no
admin entry committed (`noAdminAbove`), so the fold's auth state at every committed prefix is disabled
(`kvFold_disabled_of_lb`); `raftRequest`'s `appliedErrM` ties the auth layer's verdict to that state
(`modelOutM false` = `authTie`), which grants every request (`kvGrantedL_of_disabled`): the apply's error is
one of `kvApplyErrIs` (`kvApplyErrIs_of_res`, `appliedErr_kvApplyErrIs`'s cases at that verdict).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **At the setting `false`, the fold's auth state at a committed prefix is disabled**: the prefix is
equivalent to one of the server's log (`srvReqLogLb_of_rlogLb`), a prefix of the KV invariant's, along
which no admin entry has committed (`kvInv`'s `au = false → noAdminAbove`), so no `AuthEnable`
(`kvFold_off`; `authStateAt_disabled`'s path). -/
theorem kvFold_disabled_of_lb (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (hau : γk.au = false) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜(kvFold γk A).1.enabled = false⌝ := by
  have hT : ∀ (N : Namespace), (↑N : CoPset) ⊆ ⊤ := fun _ _ _ => CoPset.mem_full
  iintro #Hkv #Hrl #HA
  imod srvReqLogLb_of_rlogLb γ ⊤ (hT _) A $$ Hrl HA with ⟨%L₀, #HL₀, %heqv⟩
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hki, -⟩
  have HkvM := kvMainN_sub_of (hT kvN)
  iinv Hki with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  ihave ⟨HL, %Hp⟩ := srvReqLogLb_prefix γ L L₀ $$ [HL HL₀]
  · iframe HL HL₀
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  obtain ⟨-, -, -, hc, -, -, -, -, -, hnae⟩ := Hok
  rw [kvFold_eqv γ γk A L₀ heqv hc]
  exact (kvFold_off γk L₀ (noAuthEnable_sub _ (fun m hm => Hp.subset hm)
    (noAuthEnable_of_noAdminAbove _ _ (hnae hau)))).1

/-- **A KV write's apply result, with no auth rejection, carries one of `kvApplyErrIs`**
(`appliedErr_kvApplyErrIs`'s cases, at a verdict `hnauth` given instead of the chain's mode). -/
theorem kvApplyErrIs_of_res (rq : apply.IRRModel) (hm : apply.HeaderModel) (hrq : kvWriteIrr rq)
    (y y' : apply.ApplyKV) (out : apply.ApplyOut)
    (hstep : apply.applyStep (apply.withHeader rq hm) true y y' out)
    (hnauth : ∀ o skip, out = .dispatched o skip → o ≠ .rejected .auth)
    (ar : Loc) (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (err : GoInterface)
    (hv : v.Err' = err) (hnn : ar ≠ null) (hne : err ≠ GoInterface.nil) :
    (ar ↦□ v : IProp GF) ∗ apply.applyResultIs (apply.withHeader rq hm) true y.log ar out ⊢
      kvApplyErrIs err := by
  obtain ⟨hna, hkd⟩ := needAdminPermission_withHeader_kv rq hm hrq
  iintro ⟨#Hv, Hres⟩
  subst hv
  rcases out with _ | _ | ⟨o, skip⟩
  · simp only [apply.applyResultIs]
    icases Hres with %Hn
    exact absurd Hn hnn
  · have h1 : apply.needAdminPermission (apply.withHeader rq hm) = true := hstep.1
    rw [hna] at h1; cases h1
  · have hds := hstep.2.1
    have hst : apply.chainStep apply.backendStep y.chain (apply.withHeader rq hm) y.log o := by
      unfold apply.dispatchStep at hds
      rcases hkd with h | h | h <;> simpa [h, apply.preV3Kind, apply.storeKind] using hds
    have hna' : o ≠ .rejected .auth := hnauth o skip rfl
    have hnnp : o ≠ .rejected .notPrimary := fun h => chainStep_noNotPrimary _ _ _ (h ▸ hst)
    simp only [apply.applyResultIs, apply.dispatchResult, or_true, ↓reduceIte]
    icases Hres with ⟨-, %v', #Hv', Hans, -⟩
    icombine Hv Hv' gives %Hvv
    subst Hvv
    rcases hkd with h | h | h
    · isimp only [apply.dispatchAnswer, h] at Hans
      icases Hans with ⟨%op, %r, -, Hans⟩
      cases o with
      | rejected k =>
        isimp only [apply.putAnswerIs, apply.putOutcomeIs] at Hans
        icases Hans with ⟨-, Hans⟩
        iapply (rejErrIs_kvApply _ k _ (fun hk => hna' (by rw [hk])) (fun hk => hnnp (by rw [hk]))
          putRejErr_check) $$ Hans
      | applied l ns =>
        isimp only [apply.putAnswerIs, apply.putOutcomeIs] at Hans
        icases Hans with ⟨⟨-, Hans⟩, -⟩
        iapply (noSpaceErrIs_kvApply ns _ hne) $$ Hans
    · isimp only [apply.dispatchAnswer, h] at Hans
      icases Hans with ⟨%op, %r, -, Hans⟩
      cases o with
      | rejected k =>
        isimp only [apply.deleteAnswerIs, apply.deleteOutcomeIs] at Hans
        icases Hans with ⟨-, Hans⟩
        iapply (rejErrIs_kvApply _ k _ (fun hk => hna' (by rw [hk])) (fun hk => hnnp (by rw [hk]))
          (fun e => by exact false_elim)) $$ Hans
      | applied l ns =>
        isimp only [apply.deleteAnswerIs, apply.deleteOutcomeIs] at Hans
        icases Hans with ⟨⟨-, Hans⟩, -⟩
        iapply (noSpaceErrIs_kvApply ns _ hne) $$ Hans
    · isimp only [apply.dispatchAnswer, h] at Hans
      icases Hans with ⟨%t, %r, -, Hans⟩
      cases o with
      | rejected k =>
        isimp only [apply.txnAnswerIs, apply.txnOutcomeIs] at Hans
        icases Hans with ⟨-, Hans⟩
        iapply (rejErrIs_kvApply _ k _ (fun hk => hna' (by rw [hk])) (fun hk => hnnp (by rw [hk]))
          (fun e => txn.checkErrIsAt_checkErrIs _ _ e)) $$ Hans
      | applied l ns =>
        isimp only [apply.txnAnswerIs, apply.txnOutcomeIs] at Hans
        icases Hans with ⟨⟨-, Hans⟩, -⟩
        iapply (noSpaceErrIs_kvApply ns _ hne) $$ Hans

/-- **A KV write's apply error, from the proposer's view, keeps `kvApplyErrAt`** (hServe G3′): at the
setting `true` it says nothing; at `false` the fold's auth state at the committed prefix the entry met
is disabled (`kvFold_disabled_of_lb`), which `modelOutM false`'s `authTie` makes the auth layer's verdict
a grant, so no `.rejected .auth` (`kvGrantedL_of_disabled`), and the error is one of `kvApplyErrIs`
(`kvApplyErrIs_of_res`). The result is kept. -/
theorem appliedErrM_kvApplyErrAt (au : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (rq : apply.IRRModel) (hm : apply.HeaderModel) (F : mvcc.Log) (err : GoInterface)
    (Q : List EntryModel → IProp GF) (hrq : kvWriteIrr rq) (hne : err ≠ GoInterface.nil) :
    isServerReqM au s E ρ ⊢ appliedErrM au E ρ (apply.withHeader rq hm) F err Q ={⊤}=∗
      appliedErrM au E ρ (apply.withHeader rq hm) F err Q ∗ kvApplyErrAt au err := by
  iintro #Hsrv H
  cases au with
  | true =>
    imodintro
    iframe H
    iapply kvApplyErrAt_true
  | false =>
  obtain ⟨-, hkd⟩ := needAdminPermission_withHeader_kv rq hm hrq
  have h0 : (apply.withHeader rq hm).leaseRevokeClaim = W64 0 := by
    rcases hrq with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨tw, rfl⟩ <;> rfl
  have hak : apply.authKVKind (apply.dispatchKind (apply.withHeader rq hm)) = true := by
    rcases hkd with h | h | h <;> rw [h] <;> rfl
  ihave %hau := isServerReqM_au false s E ρ $$ Hsrv
  ihave #Hkv := isServerReqM_kvInv false s E ρ $$ Hsrv
  ihave #Hs2 := (isServerReqM_split false s E ρ).1 $$ Hsrv
  icases Hs2 with ⟨⟨%vf, #Hf⟩, -, -⟩
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, #Hrn, -⟩
  iunfold srvRaftNode at Hrn
  icases Hrn with ⟨%n, -, #Hrp⟩
  iunfold raftPropose at Hrp
  icases Hrp with ⟨%ni, -, #HrI, -⟩
  iunfold appliedErrM at H
  icases H with ⟨%ar, %v, %L, #Hv, %He, #HL, Hr, #HQ, #HaT⟩
  imod kvFold_disabled_of_lb ρ.raft ρ.kv L hau $$ Hkv HrI HL with %hen
  iunfold resultIsM at Hr
  icases Hr with ⟨%Hnn, %y, %y', %out, %Hs, %Hao, Hres, Hc, Hm, #Ht, #HrP⟩
  have Hstep := apply.applyStep_of_Cl (apply.not_claimSkips_claim0 h0) Hs.1
  obtain ⟨st, lt, hf, htie⟩ := Hs.2.2.2
  have hst : st.enabled = false := by rw [hf] at hen; exact hen
  have hnauth : ∀ o skip, out = .dispatched o skip → o ≠ .rejected .auth := fun o skip ho hrej =>
    ((htie hak h0 o skip ho).1.1 hrej) (kvGrantedL_of_disabled st _ _ hst)
  ihave ⟨⟨-, Hres⟩, #Hk⟩ := persistent_entails_left
    (kvApplyErrIs_of_res (GF := GF) rq hm hrq y y' out Hstep hnauth ar v err He Hnn hne) $$ [Hres]
  · iframe Hv Hres
  imodintro
  isplitl
  · iapply (appliedErrM_intro false E ρ _ F err Q ar v L y y' out He Hnn Hs Hao) $$ HL Hv Hres Hc Hm Ht HrP HQ HaT
  iunfold kvApplyErrAt
  iintro !> -
  iexact Hk

end lemmas

end EtcdGrove
end Perennial
