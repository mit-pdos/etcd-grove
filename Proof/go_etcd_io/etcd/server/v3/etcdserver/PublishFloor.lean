/- A publishing member can carry a lower bound from its previous generation to
the proposal's commit point. Results registered with raft must ignore fillers,
so compare the requested entries of the logs. The ordinary request contracts
are recovered by disabling this extra observation. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnce
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The requested entries through the previous generation's floor precede
the successful publication, regardless of the intervening raft fillers. -/
def publishFloor (H L : List EntryModel) : Prop :=
  opsOf (H.map EntryModel.toLE) <+: opsOf (L.map EntryModel.toLE)

/-- At commit the update already owns the requested log. Use that ownership
to check the earlier lower bound. An abort returns the original update. -/
theorem publishFloor_au (γ : ServerRaftNames) (bytes : List w8) (H : List EntryModel) :
    srvReqLogLb (GF := GF) γ H ∗ srvPropAu1 γ bytes (fun _ => iprop(True)) ⊢
      srvPropAu1 γ bytes (fun L => iprop(⌜publishFloor H L⌝)) ∗
        srvQInv γ (fun L => iprop(⌜publishFloor H L⌝)) := by
  iintro ⟨#Hhigh, Hau⟩
  isplitl [Hau]
  rotate_left
  · iapply srvQInv_of_eq _ _ (by intro A B he; simp only [publishFloor, he.2.2])
  unfold srvPropAu1
  iauintro
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hacc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  icases Hacc with ⟨%L, HL, Hcl⟩
  icases srvReqLogLb_prefix γ L H $$ [$HL $Hhigh] with ⟨HL, %hp⟩
  imodintro
  iexists L
  iframe HL
  isplit
  · icases Hcl with ⟨Habort, -⟩
    iintro HL
    imod Habort $$ HL with Hau
    imodintro
    iexact Hau
  icases Hcl with ⟨-, Hcommit⟩
  iintro %e He
  imod Hcommit $$ %e He with -
  imodintro
  iintro !>
  ipureintro; exact opsOf_prefix (hp.map _)

/-- The publication is a real requested entry. Its log is strictly longer
in requested entries, which determines the order of the comparable prefixes. -/
theorem publishFloor_extend (H L L' : List EntryModel) (γ : ServerRaftNames) (e : EntryModel)
    (h : publishFloor H L) (he : e.data ≠ []) (heq : srvEqv γ (L ++ [e]) L')
    (hc : H <+: L' ∨ L' <+: H) : H <+: L' := by
  rcases hc with hgood | hbad
  · exact hgood
  exfalso
  have hp := (opsOf_prefix (hbad.map EntryModel.toLE)).length_le
  rw [← heq.2.2, List.map_append, opsOf_append,
      opsOf_nofill ([e].map EntryModel.toLE) (by
        have : ¬ e.toLE.isFiller ∧ ¬ e.toLE.isEmptyV2 := ⟨fun h => he h.1, fun h => he h.1⟩
        simpa using this),
      List.length_append, List.length_map, List.length_singleton] at hp
  exact Nat.not_lt_of_ge (List.IsPrefix.length_le h) hp

/-- A proposal with an ordinary trivial result can ask for its position
relative to a previously acquired requested-log bound. -/
def reqPropOkPublish (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) : IProp GF :=
  iprop(∃ H : List EntryModel, srvReqLogLb γ H ∗ reqPropOkMC on γ γk Gb rq (fun _ _ => iprop(True)) ∗
    ⌜Qh = fun _ L => iprop(⌜publishFloor H L⌝)⌝)

/-- Use the publishing row only on the readiness path. -/
def reqPropOkFor (floor : Bool) (on : Bool) (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq : apply.IRRModel)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) : IProp GF :=
  bif floor then reqPropOkPublish on γ γk Gb rq Qh else reqPropOkMC on γ γk Gb rq Qh

theorem kv_prop_au_for (floor on : Bool) (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (Gb : apply.HeaderModel → IProp GF) (rq rq' : apply.IRRModel) (hm : apply.HeaderModel)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (hd : d ≠ [])
    (hdec : apply.irrDecode d = some rq') (hw : rq' = apply.withHeader rq hm)
    (hk : apply.irrPutsLe etcdKeyMax rq') (id : w64) (γf : GName) (hid : apply.irrId rq' = some id)
    (hau : γk.au = on) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvCertInv γ γk -∗ srvRaftLogInv γ -∗
      idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗
      □ (⌜on = true⌝ → Gb hm) -∗
      reqPropOkFor floor on γ γk Gb rq Qh ={⊤}=∗ srvPropAu1 γ d (Qh hm) ∗ srvQInv γ (Qh hm) := by
  cases floor
  · exact kv_prop_au_M on γ γk d Gb rq rq' hm Qh hd hdec hw hk id γf hid hau
  simp only [reqPropOkFor, Bool.cond_true, reqPropOkPublish]
  iintro #Hkv #Hcert #Hlog #Hcl #Hreg #Hhdr ⟨%H, #Hhigh, Hok, %hq⟩
  subst Qh
  imod kv_prop_au_M on γ γk d Gb rq rq' hm (fun _ _ => iprop(True)) hd hdec hw hk id γf hid hau
      $$ Hkv Hcert Hlog Hcl Hreg Hhdr Hok with ⟨Hau, -⟩
  imodintro
  iapply publishFloor_au γ d H
  iframe Hhigh Hau
open go_etcd_io.etcd.api.v3

/-- The grant carried by a stamped proposal requires the authenticated binding.
The proposal rule uses it only when auth is enabled. -/
abbrev stampedHeaderBound (s : Loc) (E : apply.AEnv GF) (tok : Option GoString) :=
  hdrBoundM true s E tok

abbrev EtcdServer.processInternalRaftRequestOnce.specFloor (floor : Bool) : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (p : Loc) (rq : apply.IRRModel)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (P : IProp GF) (F : mvcc.Log),
  rq.id = W64 0 →
  apply.irrDepthOk rq →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ trace.spanCtxOk ctx ∗ irrNoHdrIs p rq ∗
      (P ∧ reqPropOkFor floor ρ.kv.au ρ.raft ρ.kv (stampedHeaderBound s E tok) rq Qh) ∗
      (∃ h0 : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0) ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"processInternalRaftRequestOnce"))
      (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (res : Loc) (err : GoInterface), RET (PairV #res #err); srvLeadTimeReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
          ⌜rq' = apply.withHeader rq hm⌝ ∗ apply.resTrace res ∗
          ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ resPostM ρ.kv.au E ρ rq' F res L ∗
            pubAfterM ρ.kv.au E ρ rq' L ∗ □ Qh hm L ∗ hdrBoundM ρ.kv.au s E tok hm) ∨
       (⌜res = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ propErrIs err ∗ propFailIs E.authMode err ∗ srvMaybeDeposited ρ rq ∗
         □ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled err -∗ False) ∗
         (propFailRestIs err ∨ P))) }}


abbrev EtcdServer.raftRequest.specFloor (floor : Bool) : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (p : Loc) (rq : apply.IRRModel)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (P : IProp GF) (F : mvcc.Log),
  rq.id = W64 0 →
  apply.irrDepthOk rq →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvLeadTimeReader s ∗ E.RD ∗ idCred ρ.ids 1 ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗ trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗ irrNoHdrIs p rq ∗
      (P ∧ reqPropOkFor floor ρ.kv.au ρ.raft ρ.kv (stampedHeaderBound s E tok) rq Qh) ∗
      (∃ h0 : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0) ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"raftRequest"))
      (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (resp err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel)
          (L : List EntryModel),
          ⌜rq' = apply.withHeader rq hm⌝ ∗ srvRLogLb ρ.raft L ∗
          appliedOkM ρ.kv.au E ρ rq' F resp L ∗ pubAfterM ρ.kv.au E ρ rq' L ∗ □ Qh hm L ∗
          hdrBoundM ρ.kv.au s E tok hm) ∨
       (⌜resp = GoInterface.nil ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
         ((∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel),
            ⌜rq' = apply.withHeader rq hm⌝ ∗ appliedErrM ρ.kv.au E ρ rq' F err (Qh hm) ∗
            hdrBoundM ρ.kv.au s E tok hm) ∨
          (propErrIs err ∗ propFailIs E.authMode err ∗ srvMaybeDeposited ρ rq ∗
            □ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled err -∗ False) ∗
            (propFailRestIs err ∨ P))))) }}

end Perennial.EtcdGrove
