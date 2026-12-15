/- The active revoke writer receives a close only after both the claim
and the authorization checks have passed. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RevokeCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.apply
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply
open mvcc.api (MvccName mvccLeases mvccBackend hookIs)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

def revokeGate (tracked v3 : Bool) (E : AEnv GF) (rq : IRRModel) (cl : w64) : Prop :=
  if tracked then v3 = true ∧ dispatchKind rq = .leaseRevoke
  else v3 = true → dispatchKind rq = .leaseRevoke → ¬ claimSkips cl rq v3 →
    E.PrB = fun _ _ => iprop(True)

def bkToksRev (E : AEnv GF) (Ch : KChan GF) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF) (cl : w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := bkRd) : IProp GF :=
  iprop(∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ bkRT B ∗
    mvcc.api.hookRun (E.Pk B) E.f Pre Q (BLf B) ∗
    (∀ id : w64, ⌜rq.leaseRevoke = some id⌝ -∗ ⌜¬ claimSkips cl rq true⌝ -∗
      ⌜∃ oc, X oc ∧ oc ≠ .rejected .auth⌝ -∗ revokeUpdate E Ch B id log T Q Post))

def kvOwnPreRev (tracked v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain)
    (rq : IRRModel) (log : mvcc.Log) (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF)
    (cl : w64) (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := bkRd) : IProp GF :=
  if tracked then iprop(kvOwn E log ∗ bkToksRev E Ch rq log T X Pre Q Post cl BLf ∗ Pre)
  else kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf

theorem kvOwnPreRev_kvOwn {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF}
    (tracked v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel)
    (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    kvOwnPreRev tracked v3 E Ch c rq log T X Pre Q Post cl BLf ⊢ kvOwn E log ∗ bkRTOf E ∗ Pre := by
  cases tracked
  · exact kvOwnPre_kvOwn v3 E Ch c rq log T Pre Q Post
  simp only [kvOwnPreRev, ↓reduceIte]
  iintro ⟨Hk, Ht, HPre⟩
  iunfold kvOwn at Hk
  icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
  iunfold kvBk at Hbk
  icases Hbk with ⟨%B, Hmb, Htk, Hhk, Htie⟩
  iunfold bkToksRev at Ht
  ihave ⟨Htie, Hrt, -⟩ := Ht $$ %B Htie
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  iframe HPre Hrt
  iunfold kvOwn
  iframe Hw Hll Hrd
  iunfold kvBk
  iexists B
  iframe Hmb Htk Hhk Htie

theorem rdLend_kvOwnPreRev {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF}
    (tracked v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (W : IProp GF)
    (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (Pre Q Post Y : IProp GF) :
    ⊢ rdLend E iprop(W ∗ kvOwnPreRev tracked v3 E Ch c rq log T X Pre Q Post cl BLf ∗ Y) := by
  cases tracked
  · exact rdLend_kvOwnPre v3 E Ch c rq W log T Pre Q Post Y
  simp only [kvOwnPreRev, ↓reduceIte]
  unfold rdLend
  iintro !> ⟨HX, ⟨Hk, Ht⟩, HY⟩
  iunfold kvOwn at Hk
  icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
  iframe Hrd
  iintro Hrd
  iframe HX HY Ht
  iunfold kvOwn
  iframe Hw Hbk Hll Hrd

end Perennial.EtcdGrove.apply
