/-
**The applied index's jump inside `applySnapshot`** (pr-nocrash/etcd-22529, 2026-11-27). Lean-first
(no Rocq counterpart).

etcd-io/etcd#22529 makes `applySnapshot` store the snapshot's index into `s.appliedIndex`
(`s.setAppliedIndex(ep.appliedi)`, then `s.setTerm(ep.appliedt)`) once the store, the lessor, the
alarm and auth stores and the cluster are restored. The atomic may only hold an index the ghost
applied index has reached (`srvAppliedBodyM`'s `v ≤ a`), so the ghost index jumps there, inside
`applySnapshot`, instead of after it in `applyAll` (`applied_jumpM`). What the jump takes that the
walk has at that point: the store's lower bound at the image's log, from the apply thread's state of
the restored store (`wStQ_kvLogLb`), and, with auth on, the auth state after the image's log
published, from the auth row the walk moved to the new backend (`snapAuthRowM_pub`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyAuthM

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section store
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable {Nx : mvcc.Log → IProp GF} {Cp : Int → IProp GF}
variable [hNxP : ∀ l, Persistent (Nx l)] [hNxT : ∀ l, Timeless (Nx l)]
variable [hCpP : ∀ c, Persistent (Cp c)] [hCpT : ∀ c, Timeless (Cp c)]

/-- **The store has reached the apply thread's log** (`writer_facts`' lower bound, without the
reachability law): the apply thread's share of the store's state at `log` is the invariant's, whose
committed log is the authority of `kvLogLb γs`. -/
theorem wStQ_kvLogLb (Hp : mvcc.api.persistent.law (GF := GF)) (kv : GoInterface) (γ : mvcc.api.MvccName)
    (γs : srvApi.KVSNames) {q : Qp} (log : mvcc.Log) (c : Int) :
    srvApi.kvStoreInvG (GF := GF) kv γ Nx Cp γs ⊢
      srvApi.wStQ γs q log c ={⊤}=∗ srvApi.wStQ γs q log c ∗ srvApi.kvLogLb γs log := by
  haveI := fun σ => Hp.2.2.2.2.2.1 γ σ
  haveI := srvApi.kvStoreInvG_persistent Hp kv γ Nx Cp γs
  iintro #Hk Hw
  iunfold srvApi.kvStoreInvG at Hk
  icases Hk with ⟨#Hm, #Hinv⟩
  iunfold srvApi.wStQ at Hw
  icases Hw with ⟨Hw1, Hw2⟩
  iinv Hinv with ⟨%σ, >Hs, >Hst, >Hcr, >Hsl, >Hnl, >#Hnx1, >#Hnx2, >#Hrc, >#Hco⟩ Hclose
  icombine Hst Hw1 gives %H1
  ihave #Hslb := monoListLbOwn_get γs.slog 1 σ.log $$ Hsl
  imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
  · inext
    iexists σ
    iframe Hs Hst Hcr Hsl Hnl Hnx1 Hnx2 Hrc Hco
  imodintro
  have hl : σ.log = log := (Prod.mk.inj H1.2).1
  iunfold srvApi.wStQ
  iframe Hw1 Hw2
  iunfold srvApi.kvLogLb
  rw [← hl]
  iexact Hslb

end store

section auth
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Publication at the auth row `applySnapshot` moved to the new backend, with auth on**
(`srvAuthApplyResB_publish`'s, at `snapAuthRowM`'s `on` row): the base applier's publication
(`srvUberBase`'s `authPublishM`) and the row at the state `st` give a published index recording `st`,
the row kept. -/
theorem snapAuthRow_pubOn (s : Loc) (E : apply.AEnv GF) (ua : GoInterface) (ast : Loc)
    (st : auth.AuthState) (dn : mvcc.KBReal) (Pk : IProp GF) (f : GoFunc) (γa : auth.AuthNames)
    (hM : E.authMode = .on γa) :
    srvAuthStoreAddr s ↦□ auth.authIface ast ⊢
      iprop(srvUberBase (GF := GF) s ua E ∗ authApplyResB (.on γa) ast st dn Pk f E.RD) ={⊤}=∗
      iprop(srvUberBase s ua E ∗ authApplyResB (.on γa) ast st dn Pk f E.RD) ∗
        authPubAt (.on γa) st := by
  iintro #Hf ⟨#Hb, HB⟩
  ihave #Hb' := Hb
  iunfold srvUberBase at Hb'
  icases Hb' with ⟨%au, %le, #Hauf, -, -, -, %stl', %Hau, #HPub, -⟩
  subst Hau
  icombine Hf Hauf gives %Hst
  have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
  have hEq : stl' = ast := by first | exact Hst' | exact Hst'.symm
  ihave #HPub' : authPublishM (GF := GF) (.on γa) ast $$ []
  · rw [← hEq, ← hM]; iexact HPub
  irevert HB
  unfold authApplyResB
  iintro ⟨%hs, %P0, %f0, %T, %be, Ho, HX, #Hw, HT, ⟨%K, #Hlife⟩, Hpt, Htp, %Hl, #Hwa, #Hsteps,
    #Hins, HRD⟩
  iunfold auth.authOwnFu at Ho
  icases Ho with ⟨Ho, Hfuel⟩
  iunfold auth.authWHeld at HT
  icases HT with ⟨Htok, Hbk⟩
  ihave HR := (auth.authPubRes_on γa T K).2 $$ [Htok Hpt]
  · iframe Hlife Htok Hpt
  imod authPubAt_publish γa ast hs st Hl T K $$ HPub' HR Ho HX with ⟨HR, Ho, HX, #Hpa⟩
  icases (auth.authPubRes_on γa T K).1 $$ HR with ⟨-, Htok, Hpt⟩
  imodintro
  isplitl [Ho Hfuel HX Htok Hbk Hpt Htp HRD]
  · isplitr
    · iexact Hb
    iexists hs, P0, f0, T, be
    iunfold auth.authOwnFu
    iframe Ho Hfuel HX Hw Hpt Htp Hwa Hsteps Hins HRD
    isplitl [Htok Hbk]
    · iunfold auth.authWHeld; iframe Htok Hbk
    isplitr
    · iexists K; iexact Hlife
    ipureintro; exact Hl
  iexact Hpa

/-- **The auth state at the image's log, published, in every mode** (`appliedPubM`, what
`applied_jumpM` takes): with auth on, from the row (`snapAuthRow_pubOn`); `True` off; in the mode
`any` the published state is `True`. -/
theorem snapAuthRowM_pub (s : Loc) (E : apply.AEnv GF) (ua : GoInterface) (ast : Loc)
    (γr : ReadNames) (A' : List EntryModel) (dn : mvcc.KBReal) (Pk : IProp GF) (f : GoFunc)
    (i : w64) (hiL : uint.Z i = uint.Z γr.raft.ai0 + A'.length) :
    srvAuthStoreAddr s ↦□ auth.authIface ast ⊢ srvRLogLb γr.raft A' -∗
      snapAuthRowM (GF := GF) E.authMode s E ua ast γr A' dn Pk f ={⊤}=∗
      snapAuthRowM E.authMode s E ua ast γr A' dn Pk f ∗ appliedPubM E.authOn E γr i := by
  unfold apply.AEnv.authOn
  cases hM : E.authMode with
  | off =>
    simp only [auth.AuthMode.isOn_off]
    iintro #Hf #HA H
    imodintro
    iframe H
    unfold appliedPubM
    itrivial
  | any =>
    simp only [auth.AuthMode.isOn_any]
    iintro #Hf #HA H
    imodintro
    iframe H
    unfold appliedPubM
    iexists A'
    iframe HA
    isplitr
    · ipureintro; exact hiL
    rw [hM]
    unfold authPubAt
    itrivial
  | on γa =>
    simp only [auth.AuthMode.isOn_on]
    unfold snapAuthRowM
    iintro #Hf #HA H
    imod (snapAuthRow_pubOn s E ua ast (srvAuthAtLog γr.kv srvAuthSt0 A') dn Pk f γa hM) $$ Hf H
      with ⟨H, #Hp⟩
    imodintro
    iframe H
    unfold appliedPubM
    iexists A'
    iframe HA
    isplitr
    · ipureintro; exact hiL
    rw [hM]
    unfold srvAuthAtLog
    iexact Hp

end auth

end EtcdGrove
end Perennial
