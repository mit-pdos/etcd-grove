/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__confirmLeaseClaim.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): a fresh read (at the server's context, inside
`leaseFreshRead` since `lease-fix4`), the claim checks, and the `Swap` of a fresh confirmation, whose `done` is a
fresh close-once channel with its close token, into `leaseConf`: the old confirmation's token comes
out of the invariant with it, and pays its one `close(old.done)` (`lease.wp_once_close`), so no channel
is closed twice. (#90 S7b, pg38; coordinator-E #84 7601674157) `LeaseClaimCurrent` is asked at the prefixes of
`leaseFreshRead`'s registration (`appliedPrefix_choose`), so an answer `true` makes the registration a stamp of the
claim (`stampOkK`, `regs_claims_le`), in a revocable deployment: what the confirmation carries (`confPtrOk`'s
conjunct, ledger "2026-12-11 pg38 (S7b)"; stored since pg40, coordinator-E #84 7602306279). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__confirmLeaseClaim
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseFreshRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseClaimCurrent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 2000000 in
theorem EtcdServer.confirmLeaseClaim.wp_proof
    (hFR : EtcdServer.leaseFreshRead.spec (GF := GF) (hG := hG))
    (hLC : EtcdServer.LeaseClaimCurrent.spec (GF := GF) (hG := hG)) :
    EtcdServer.confirmLeaseClaim.spec (GF := GF) (hG := hG) := by
  intro s E γr et tm claim au
  wp_start as ⟨#Hr, #Het, #Htm, Hrrd⟩
  ihave ⟨#Hci, #Hcf⟩ := isServerReadM_leasePrimary _ _ _ _ $$ Hr
  -- (#90 S7b, pg36, T3′) the applied index's invariant (`LeaseClaimCurrent`'s floor)
  ihave #HrA := Hr
  iunfold isServerReadM at HrA
  icases HrA with ⟨%vA, #HvA⟩
  iunfold srvReadFieldsAtM at HvA
  icases HvA with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hainv, -⟩
  wp_auto
  imod (committedAtLeast_zero γr) with #Hz0
  wp_apply hFR s E γr et tm _ (W64 0) $$ [Hrrd] as %c %err ⟨Hrrd, -, Hreg, -⟩
  · iframe #; iframe Hrrd
  (try wp_auto)
  cases err with
  | ok ei =>
    (try wp_auto)
    iapply HΦ
    iexact Hrrd
  | nil =>
    (try wp_auto)
    -- (#90 S7b, pg38) the registration's claims as applied prefixes `Ps` (none outside a revocable deployment),
    -- and the stamp they make of a claim bounding them
    ihave ⟨%Ps, #HPs, Hst⟩ : ∃ Ps : List (List EntryModel), ([∗list] P ∈ Ps, appliedPrefixLb γr P) ∗
        (⌜∀ P ∈ Ps, uint.Z (kvClaim γr.kv P) ≤ uint.Z claim⌝ -∗ ⌜γr.kv.lm = .revocable⌝ -∗
          ∃ τc : Rat, stampOkK γr.kv claim τc ∗ lease.xAnchorAt c τc) $$ [Hreg]
    · by_cases hrev : γr.kv.lm = .revocable
      · ihave ⟨%τc, %i, %S, #Hidx, #Hanc, Hap⟩ := Hreg $$ %hrev
        ihave #Hall := Hap $$ %rfl
        icases appliedPrefix_choose γr S $$ Hall with ⟨%Ps, %hS, #HA⟩
        iexists Ps
        iframe HA
        iintro %hle %_
        iexists τc
        iframe Hanc
        iunfold stampOkK
        iexists i, S
        iframe Hidx
        ipureintro
        exact regs_claims_le γr.kv S Ps claim hS hle
      · iexists []
        isplitr
        · iapply BigSepL.bigSepL_nil.2; iempintro
        · iintro %_ %hl
          exact absurd hl hrev
    wp_apply hLC s E.γcl _ claim none E γr Ps _ rfl $$ [] as %cur ⟨-, %Hle, -⟩
    · iframe #
      iunfold claimHalfOpt
      (try isplitr) <;> first | itrivial | (iapply (BigSepL.bigSepL_nil_intro (PROP := IProp GF) (P := iprop(True))); ipureintro; trivial)
    (try wp_auto)
    cases cur with
    | false =>
      (try wp_auto)
      iapply HΦ
      iexact Hrrd
    | true =>
      -- (#90 S7b, pg38) the stamp of `claim` (`confPtrOk`'s conjunct, ledger "2026-12-11 pg38 (S7b)")
      ihave Hstamp := Hst $$ %(Hle rfl)
      (try wp_auto)
      wp_apply (srvClaimMine_wp_load s E.γcl) $$ [] as %m -
      · iframe #
      (try wp_auto)
      -- `s.leaseClaimMine.Load() != claim`: the return, or the confirmation
      wp_if_destruct
      all_goals first
        | ((try wp_auto); iapply HΦ; iexact Hrrd; done)
        | skip
      -- the fresh confirmation: its `done` a close-once channel with its token
      wp_apply +noauto chan.wp_make1 (V := Unit) as %dc %γc ⟨#Hch, -, Hown⟩
      imod (token_alloc (GF := GF)) with ⟨%γt, Htok⟩
      imod (inv_alloc lease.onceChanN ⊤ (lease.onceChanInv γc γt)) $$ [Hown] with #Hoi
      · inext; iunfold lease.onceChanInv; iexists .Idle; dsimp only; iframe Hown
      ihave #Hrecv : lease.onceRecv (GF := GF) dc γt $$ []
      · iunfold lease.onceRecv; iexists γc; iframe Hch Hoi
      -- `wp_auto` allocates the confirmation (`«$a0_ptr»`)
      wp_auto_lc 2
      ipersist «$a0»
      ihave Hnew : confPtrOk (GF := GF) γr.kv «$a0_ptr» $$ [Htok Hstamp]
      · iunfold confPtrOk; iright; iexists _, γt; iframe «$a0» Htok Hrecv
        -- (#90 S7b, pg40) the confirmation carries the stamp of its claim; (#90 S8a, pg46) and its reading's
        -- anchor, the confirmation's `at` being `c`
        iintro %hrev %_
        ihave ⟨%τc, #Hs, #Ha⟩ := Hstamp $$ %hrev
        iexists τc
        iframe Hs
        iexact Ha
      (try wp_auto)
      wp_apply (srvLeaseConf_wp_swap γr.kv s «$a0_ptr») $$ [Hlc1 Hlc2 Hnew] as %old Hold
      · iframe #; iframe Hlc1 Hlc2 Hnew
      (try wp_auto)
      iunfold confPtrOk at Hold
      icases Hold with (%Hnil | ⟨%oc, %γo, #Ho, #Hor, Hot, -⟩)
      · subst Hnil
        (try wp_auto)
        iapply HΦ
        iexact Hrrd
      ihave ⟨Ho2, %Honn⟩ := typedPointsto_not_null_dup _ _ _ $$ Ho
      iStructNamed Ho2
      -- `if old != nil`: it is not (`Honn`)
      simp only [show decide (old = null) = false from decide_eq_false Honn, Bool.not_false]
      (try wp_auto)
      wp_apply (lease.wp_once_close oc.done' γo) $$ [$Hor $Hot]
      (try wp_auto)
      iapply HΦ
      iexact Hrrd

end proof

end EtcdGrove
end Perennial
