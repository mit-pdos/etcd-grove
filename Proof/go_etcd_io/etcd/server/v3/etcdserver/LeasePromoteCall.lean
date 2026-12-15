/- The claim can be spent inside leasePromote or by its caller immediately
after ForceCommit. The latter case lets the caller advance crash recovery
state at the same time it publishes the promotion record. -/
module
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leasePromote

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

def promoteReceipt (γk : KVNames) (γl : GName) (c : Nat) : IProp GF :=
  iprop(c ↪[γk.lt.eo]□ (some γl : Option GName) ∗
    ∃ (k : w64) (τp : Rat), ⌜uint.nat k = c⌝ ∗ promoRecK γk k τp γl ∗ realTimeLbK γk τp ∗
      leasetiming.clockTieX γk)

def promoteInput (recorded : Bool) (γk : KVNames) (mid : w64) (γa γl : GName) (f c : Nat) : IProp GF :=
  if recorded then promoteReceipt γk γl c else iprop(spRow γk mid γa f ∗ ⌜f < c⌝)

def promoteOutput (recorded : Bool) (γk : KVNames) (mid : w64) (γa : GName) (c : Nat) : IProp GF :=
  if recorded then iprop(True) else spRow γk mid γa c

theorem promoteInput_spend (recorded : Bool) (γk : KVNames) (mid : w64) (γa γl : GName) (f c : Nat) :
    claimSpend (GF := GF) γk mid c ∗ promoteInput recorded γk mid γa γl f c ⊢ |={⊤}=>
      promoteOutput recorded γk mid γa c ∗ promoteReceipt γk γl c := by
  iintro ⟨#Hsp, Hrow⟩
  cases recorded
  · iunfold promoteInput at Hrow
    isimp only [Bool.false_eq_true, ↓reduceIte] at Hrow
    icases Hrow with ⟨Hr, %hf⟩
    iunfold claimSpend at Hsp
    simp only [promoteOutput, promoteReceipt, Bool.false_eq_true, ↓reduceIte]
    iapply Hsp $$ %γa %γl %f %hf Hr
  · imodintro; isplitr
    · iunfold promoteOutput; simp only [↓reduceIte]; itrivial
    · iExactEq Hrow; rfl

abbrev EtcdServer.leasePromote.specAt (recorded : Bool) : Prop :=
  ∀ (s : Loc) (γk : KVNames) (γcl : GName) (lg on : Bool) (l : GoInterface) (index : w64) (γl : GName) (ε : Nat)
    (q : Qp) (L : List w64) (mid : w64) (γa : GName) (f : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv s γcl γk ∗ srvLeaseConfInv γk s ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l ∗
      threadTok ∗ lessorEpoch γk l γl ε ∗ ⌜ε < uint.nat index⌝ ∗ lease.lessorRdPool γl ∗
      -- (S5 step 5b, ledger 2026-12-10 pg16) a share of the lessor owner's live set, lent to `Promote`
      lease.leaseLiveList γl q L ∗
      -- (S5c, pg19) the claim's evidence, and in a revocable deployment the row before spending or the record of its spend
      srvLPEv γk lg mid index L ∗
      (⌜γk.lm = .revocable⌝ -∗ srvMemberIDAddr s ↦□ mid ∗ promoteInput recorded γk mid γa γl f (uint.nat index)) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leasePromote")) (Val #index))
  {{ RET #(); threadTok ∗ lessorEpoch γk l γl (uint.nat index) ∗ lease.leaseLiveList γl q L ∗
      (⌜γk.lm = .revocable⌝ -∗ promoteOutput recorded γk mid γa (uint.nat index) ∗
        uint.nat index ↪[γk.lt.eo]□ (some γl : Option GName) ∗
        ∃ τp : Rat, promoRecK γk index τp γl ∗
          (⌜lease.xS3 ∧ ¬ lease.leasesNoExpiry⌝ -∗
            ∃ (τs : Rat) (ms D : Int), lease.epochRec γl (uint.nat index) τs ms D ∗ ⌜τp ≤ τs⌝)) }}

end Perennial.EtcdGrove
