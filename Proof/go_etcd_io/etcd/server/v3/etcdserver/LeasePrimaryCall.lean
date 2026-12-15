/- Preserve the apply thread's actual spender representation through a
lease-primary call. A crash-aware caller supplies the ForceCommit request
and the update which records the claim against its durable output. -/
module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ApplyLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePromoteCall

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

def primaryForce (recorded : Bool) (row : LeaseSpenderRow GF) (k : KVNames) (mid c : w64)
    (γl : GName) (d : mvcc.KBReal) (Post : IProp GF) : IProp GF :=
  iprop(Post -∗ ∃ (W Pk Pkh Sv : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (Hk : backend.Data → IProp GF) (X : IProp GF) (Y : backend.Data → IProp GF),
      backend.isBackendS d.γB d.P W Pk Pkh Sv d.be Pr Hk ∗ X ∗
      backend.commitReqD d.γB d.P Pk Pkh Sv d.be X Y Pr Hk ∗
      ∀ D, Y D -∗ backend.bSynced d.γB D -∗ ∀ (a : GName) (f : Nat),
        (⌜k.lm = .revocable⌝ -∗ row k mid a f ∗ ⌜f < uint.nat c⌝) -∗ |NC={⊤}=>
          Post ∗ (⌜k.lm = .revocable⌝ -∗ promoteInput recorded k mid a γl f (uint.nat c)) ∗
          (⌜k.lm = .revocable⌝ -∗ promoteOutput recorded k mid a (uint.nat c) -∗ row k mid a (uint.nat c)))

/-- An entry can promote this server only if its member id agrees.
A foreign claim can arrive before this member's first WAL save. -/
def primaryEvidence (s : Loc) (recorded : Bool) (row : LeaseSpenderRow GF) (k : KVNames)
    (lg : Bool) (mid c : w64) (L : List w64) (γl : GName) (d : mvcc.KBReal) (Post : IProp GF) : IProp GF :=
  if recorded then iprop(srvLPEv k lg mid c L ∗ (srvMemberIDAddr s ↦□ mid -∗ primaryForce recorded row k mid c γl d Post))
  else srvLPEv k lg mid c L

theorem primaryEvidence_open (s : Loc) (recorded : Bool) (row : LeaseSpenderRow GF) (k : KVNames)
    (lg : Bool) (mid c : w64) (L : List w64) (γl : GName) (d : mvcc.KBReal) (Post : IProp GF)
    (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF)
    (h : recorded = false → row = spRow) :
    primaryEvidence s recorded row k lg mid c L γl d Post ∗ backend.isBackend d.γB d.P W Pk d.be Pr ⊢
      srvLPEv k lg mid c L ∗ (srvMemberIDAddr s ↦□ mid -∗ primaryForce recorded row k mid c γl d Post) := by
  iintro ⟨Hev, #Hb⟩
  cases recorded
  · have e := h rfl
    subst row
    isplitl [Hev]
    · iExactEq Hev; rfl
    icases backend.isBackend_S d.γB d.P W Pk d.be Pr $$ Hb with ⟨%Pkh, %Sv, %Hk, #Hs⟩
    iintro -
    iunfold primaryForce
    iintro Hpost
    iexists W, Pk, Pkh, Sv, Pr, Hk, iprop(True), (fun _ => iprop(True))
    iframe Hs
    isplitr; · itrivial
    isplitr
    · iunfold backend.commitReqD; ileft; iintro !> - %D; itrivial
    iintro %D - - %a %f Hr Hnc
    imodintro; iframe Hnc Hpost
    isplitl [Hr]
    · iExactEq Hr; rfl
    · iintro - Hout; iExactEq Hout; rfl
  · iExactEq Hev; rfl

abbrev EtcdServer.ApplyLeasePrimary.specAt (recorded : Bool) (row : LeaseSpenderRow GF) : Prop :=
  ∀ (PrW : GMap GoString backend.BktData → IProp GF)
    -- (2026-12-14, #92 7696846918) the batch lock's data family, at the claim write's law (`srvBeHookedAny`'s)
    -- (codex-1 #92 7697480445) under its persistent premise `R`, given in the pre
    -- (ledger "Amendment D1 held family, layer 2") and the hook lock's held family, any
    (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) (R : IProp GF), tmClaimLaw TMs R →
  ∀ (s : Loc) (γk : KVNames) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF) (γr : ReadNames) (member : w64) (d : mvcc.KBReal)
    (dq : DFrac) (c : w64) (Pre Q Post : IProp GF) (q : Qp) (L : List w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvBeHooked s γ ci cl E (PrW := PrW) (TMs := TMs) (TMh := TMh) ∗ □ R ∗
      ⌜E.f ≠ func.nil⌝ ∗ srvLeaseFacts s γk E.γcl E.lg ∗
      -- (#90 S7b, pg34, coordinator-E #84 7600057239, 7600276006) an applied index's invariant over `E`, whose
      -- floor (`appliedFloor`) holds a `¼` of `γcl`, the apply thread's share the other `¼`
      srvAppliedInvM s E γr ∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗
      -- (claim tie step 4, ledger 2026-12-08) the apply thread's share of the backend's claim-key ghost: its `⅜`
      -- (2026-12-14, #84 7703922381: the parked `⅛` is the writer link's claim slot's, lent by `apply.lpCl`)
      dghostVar E.γck (DFrac.own apply.claimFrac38) c ∗
      -- (G1(a) part 2, ledger 2026-12-08) the apply thread's half of the backend's open-value keys' flag
      (∃ n : Nat, monoNatAuthOwn E.γok (1 : Qp).half n) ∗ srvBemuReaderAt s E.γbe E.γlv ∗ threadTok ∗
      srvLessorEpochAt row s γk (mvcc.api.mvccLeases E.γ) c ∗ ⌜uint.Z c + 1 < 2 ^ 64⌝ ∗ E.BkTie d ∗ dghostVar E.γbe dq (bkKey d) ∗ backend.plHookRO d.γB E.f ∗ apply.bkWT d ∗ apply.bkWT d ∗ apply.bkRT d ∗
      -- (2026-12-14, #84 7703922381) the lease-primary write's contract: the claim put before the close
      apply.cPreLP (E.Pk d) E.f Pre Q Post (backend.rtHeldBL d.γB d.P d.be) d E.γck c ∗ lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L ∗
      -- (S5c, pg19) the claim's evidence (`E.LPEv`, the server's): its spend, its prefix, the live list in its table
      primaryEvidence s recorded row γk E.lg member (c + W64 1) L (mvcc.api.mvccLeases E.γ) d Post }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ApplyLeasePrimary")) (Val #member))
  {{ RET #(); Post ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (c + W64 1) ∗
      dghostVar E.γck (DFrac.own apply.claimFrac38) (c + W64 1) ∗ (∃ n : Nat, monoNatAuthOwn E.γok (1 : Qp).half n) ∗
      srvBemuReaderAt s E.γbe E.γlv ∗
      threadTok ∗ srvLessorEpochAt row s γk (mvcc.api.mvccLeases E.γ) (c + W64 1) ∗ dghostVar E.γbe dq (bkKey d) ∗ apply.bkRT d ∗
      lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L }}

end Perennial.EtcdGrove
