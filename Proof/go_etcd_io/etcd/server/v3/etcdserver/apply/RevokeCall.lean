/- Revoke on a backend with a tracked lease image. The hook only runs
for a live lease, and the record deletion closes at the actual commit. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.apply
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply
open mvcc.api (MvccName mvccLeases mvccBackend hookIs)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

def revokeClose (E : AEnv GF) (B : mvcc.KBReal) (k : GoString) (P Y : IProp GF) : IProp GF :=
  iprop(∀ v, E.PrB B v ={⊤}=∗ P ∗ Y ∗ E.PrB B (mvcc.rbDel v mvcc.leaseName k))

/-- The same backend options and the additional lessor clause on the
actual lease cell. The ordinary clause remains available to raw callers. -/
def backendRevokeIs (E : AEnv GF) (Ch : KChan GF) (p : Loc) : IProp GF :=
  iprop(∃ opts : ApplierOptions, structFieldRef applierV3backend go!"options" p ↦□ opts ∗
    backendOptsOk E Ch opts ∗ ∃ li : GoInterfaceOk, ⌜opts.Lessor' = GoInterface.ok li⌝ ∗
      □ ∀ D, ⌜D = none ∨ E.PrB ≠ fun _ _ => iprop(True)⌝ -∗
        revokeClause li E.γ E.Pk E.f E.BkTie E.RO (revokeClose E) D)

instance backendRevokeIs_persistent (E : AEnv GF) (Ch : KChan GF) (p : Loc) :
    Persistent (backendRevokeIs E Ch p) := by
  unfold backendRevokeIs; infer_instance

/-- The channel output is for the exact key deletions of this lease. -/
def revokeUpdate (E : AEnv GF) (Ch : KChan GF) (B : mvcc.KBReal) (id : w64)
    (log : mvcc.Log) (T : List w64) (Q Post : IProp GF) : IProp GF :=
  domainPlan E (id ∈ T) (T.filter (· != id)) (fun X => iprop(Q -∗ ∃ x : Ch.X, Ch.I x ∗
    (Ch.O (mvcc.leaseDels (mvcc.stateAfter log) id) x -∗
      revokeClose E B (leaseKey id) (E.Pk B) X))) Post

def revokePreClose (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (r : Loc) (rq : IRRModel) (id : w64)
    (log : mvcc.Log) (T : List w64) (rs : RestM) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(⌜rq.leaseRevoke = some id ∧ dispatchKind rq = .leaseRevoke ∧ putOk log ∧
      (mvcc.stateAfter log).length ≤ 2 ^ 62⌝ ∗
    certPre E c rq log ∗ leaseRevokeIs r id ∗
    (∃ cr : Int, srvApi.wStQ E.γs E.stq log cr) ∗ leasesLive E (mvcc.stateAfter log) ∗ E.RD ∗
    chainRes c a info ∗ rdHeld E ∗ lease.lessorRevocable (mvccLeases E.γ) ∗ ltHalf E T ∗ E.RO rs ∗
    ⌜E.lm = .revocable ∧ winTgt E.win rq log T⌝ ∗
    ∃ B : mvcc.KBReal, mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ token E.γl ∗ hookIs B E.f ∗ E.BkTie B ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (bkRd B) ∗ revokeUpdate E Ch B id log T Q Post)

/-- For an untracked predicate the new callback reduces to the original
update. A raw lessor can obtain it at the empty view. -/
theorem revokeClause_plain (E : AEnv GF) (li : GoInterfaceOk)
    (h : E.PrB = fun _ _ => iprop(True)) :
    revokeClause li E.γ E.Pk E.f E.BkTie E.legacyRO ⊢
      revokeClause li E.γ E.Pk E.f E.BkTie E.RO (revokeClose E) := by
  rw [AEnv.legacyRO_eq E h]
  unfold revokeClause
  iintro #H !> %id %σ %L %rs %q %B %Pre %Q %Y %w %Φ !>
    ⟨Hmr, Hrd, Hrev, Hbk, Hhk, Htie, Hpre, Htr, Hs, Hau, Hown, Hwd, Hrvk, HK, HRO⟩ HΦ
  iapply H $$ %id %σ %L %rs %q %B %Pre %Q %Y %w
    [$Hmr $Hrd $Hrev $Hbk $Hhk $Htie $Hpre $Htr $Hs $Hown $Hwd $Hrvk $HK $HRO Hau] HΦ
  by_cases hid : id ∈ L
  · simp only [hid, decide_true, ↓reduceIte]
    iapply srvApi.auBegin_wand $$ Hau
    iintro Hend Hwit HQ
    ihave Hend := Hend $$ Hwit HQ
    iapply srvApi.auEnd_wand $$ Hend
    iintro Hcl
    iunfold revokeClose at Hcl
    rw [h]
    imod Hcl $$ %(∅ : backend.Data) [] with ⟨HP, HY, -⟩
    · itrivial
    imodintro; iframe HP HY
  · simp only [hid, decide_false, Bool.false_eq_true, ↓reduceIte]
    itrivial

theorem backendRevokeIs_plain (E : AEnv GF) (Ch : KChan GF) (p : Loc)
    (h : E.PrB = fun _ _ => iprop(True)) :
    backendIs E Ch p ⊢ backendRevokeIs E Ch p := by
  unfold backendIs backendRevokeIs
  iintro ⟨%opts, #Hopts, #Hok⟩
  iexists opts
  iframe Hopts Hok
  iunfold backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, #Hle, -⟩
  iunfold isApplyLessor at Hle
  icases Hle with ⟨-, %li, %Hli, -, #HRv, -⟩
  iexists li
  isplitr
  · ipureintro; exact Hli
  iintro !> %D %hd
  have he := hd.resolve_right (fun hn => hn h)
  subst D
  iapply revokeClause_plain E li h $$ HRv

/-- A revocation call uses the writer's channel only for a live lease. -/
def revokeCall (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜a = GoInterface.ok ai⌝ ∗
    □ (∀ (r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log) (T : List w64)
        (rs : RestM) (Pre Q Post : IProp GF) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo),
      {{ applyTok E ∗ revokePreClose E Ch c (.ok ai) info r rq id log T rs Pre Q Post }}
        (App (Val #(methods ai.ty go!"LeaseRevoke" ai.v)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          applyTok E ∗ kvPost E c (.ok ai) info rq log
            (fun o => iprop(revokeOutcomeIs resp err o ∗ revokeResAfter E rq T rs resp err o)) Pre Post
            (revokeNoEff rq T rs) }}))

instance revokeCall_persistent (E : AEnv GF) (Ch : KChan GF) (c : Chain) (a : GoInterface) :
    Persistent (revokeCall E Ch c a) := by
  unfold revokeCall; infer_instance

end Perennial.EtcdGrove.apply
