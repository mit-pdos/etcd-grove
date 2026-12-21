/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseRenewAsPrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): the own claim's `Load`, the lessor's `Renew`
(`lessor.Renew.spec`, its errors `leaseRenewErr`), on `ErrLeaseNotFound` (`errors.Is` over the error's
tree, `applyErrIs_tree`) a fresh read and a second `Renew`, then the window's wait. Lean-first.
(#90 pg81, S8b) `Renew` at the own claim's tie (its lessor, pins and epoch bound), and on `nil` the renewal's mint
(`renewAsPrimary_mint`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseRenewAsPrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseFreshRead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__waitLeaseAckWindow
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Renew
public import Spec.errors.Is
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOpsB
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCloseLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (#90 pg81, S8b: ledger pg46 (A), routes pg78 (A) and pg80 (A)) **The renewal's mint**: `Renew`'s nil arm at
the own claim's lessor `γl` (a refresh token of an epoch `ε ≥ claim`, `lessorWv γl k [id] ε`, the TTL record, the
promise within the token's bound) read through the claim tie's pins (`renewWit_of_pins`: `ε` a claim `e` owned by
`γl`, a committed prefix at `e` with `id` live, `ttlK`), the prefix's `Nodup` from the KV invariant
(`kvInv_grantIds_nodup`), and the window's stamp (`waitLeaseAckWindow`'s post): the promise is justified
(`promiseOkK_renew`) and minted (`promiseK_mint`). Two later credits: the pins' step and the mint. -/
theorem renewAsPrimary_mint (γs : ServerRaftNames) (γk : KVNames) (γl : GName) (id claim ttl : w64)
    (oτ0 : Option Nat) (hc0 : claim ≠ W64 0) :
    ⊢ kvInv (GF := GF) γs γk -∗ srvWPins γk γl -∗ £ 1 -∗ £ 1 -∗
      (⌜lease.xS3⌝ -∗ ∃ (ε n k : Nat) (x : lease.XEntry), lease.renewTok γl id ε n x ∗
        lease.lessorWv γl k [id] ε ∗ ⌜uint.nat claim ≤ ε ∧ x.t = sint.Z ttl⌝ ∗ lease.ttlRec γl id (sint.Z ttl) ∗
        (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ⌜promiseUntilK (τ0 : Rat) ttl ≤ x.E⌝)) -∗
      (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ⌜claim ≠ W64 0⌝ -∗ ∃ τc : Rat, stampOkK γk claim τc ∗
        (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ⌜(τ0 : Rat) ≤ τc + (γk.lt.D : Rat) / (1 + Clock.rho)⌝)) -∗
      |={⊤}=> (⌜γk.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗
        ∃ e : w64, validUntilUnderK γk id e (promiseUntilK (τ0 : Rat) ttl)) := by
  iintro #Hkv #Hpins Hlc1 Hlc2 Hmn Hwt
  by_cases hrv : γk.lm = .revocable
  rotate_left
  · imodintro; iintro %h; exact absurd h hrv
  by_cases hS : lease.xS3
  rotate_left
  · imodintro; iintro - %h; exact absurd h hS
  rcases oτ0 with _ | τ0
  · imodintro; iintro - - %τ1 %h; cases h
  ihave ⟨%ε, %n, %k, %x, #Htok, #Hwv, %hx, #HtR, Hpu⟩ := Hmn $$ %hS
  ihave ⟨%τc, #Hst, Hack⟩ := Hwt $$ %hrv %hS %hc0
  ihave %hpu := Hpu $$ %τ0 %rfl
  ihave %hack := Hack $$ %τ0 %rfl
  ihave Hw := renewWit_of_pins γk γl id ttl k ε hrv $$ Hpins Hwv HtR
  imod (lc_fupd_elim_later (E := ⊤)) $$ Hlc1 Hw with ⟨%e, %P, %he, #Heo, #HP, %hP, #Ht⟩
  imod kvInv_grantIds_nodup γs γk P ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv HP with %hnd
  subst he
  ihave #Hw : promiseWitK (GF := GF) γk id e $$ [HP]
  · iunfold promiseWitK; iexists P; iframe HP; ipureintro; exact ⟨hP.1, hP.2, hnd⟩
  have hcl : uint.Z claim ≤ uint.Z e := by have h1 := hx.1; word
  ihave #Hok := promiseOkK_renew γk γl id e claim n x ((τ0 : Nat) : Rat) τc ttl hcl hpu hack $$
    Hw Heo Htok Hst Ht
  ihave #Hkv' := Hkv
  ihave #Hpinv : inv promiseN (promiseInvK (GF := GF) γk) $$ []
  · iunfold kvInv at Hkv'
    icases Hkv' with ⟨-, -, #Hl, -⟩
    iunfold leaseTimeInvK at Hl
    icases Hl with ⟨#H, -⟩
    iexact H
  imod promiseK_mint γk id e _ $$ Hpinv Hlc2 Hok with #Hvu
  imodintro
  iintro - - %τ1 %h1
  cases h1
  iexists e
  iexact Hvu

set_option hygiene false in
/-- `Renew`'s post, split: its error (`leaseRenewErr`, persistent) and its nil arm's mint at the tie's lessor
`γlT` and the claim (`Hmn`, `renewAsPrimary_mint`'s). -/
local macro "renew_split" : tactic => `(tactic| (
  ihave ⟨#Hre, #HtRn, Hmn⟩ : iprop(leaseRenewErr (GF := GF) rerr ∗
      (⌜rerr = GoInterface.nil⌝ -∗ lease.ttlRec γlT id (sint.Z ttl)) ∗ (⌜rerr = GoInterface.nil⌝ -∗ ⌜lease.xS3⌝ -∗
      ∃ (ε n k : Nat) (x : lease.XEntry), lease.renewTok γlT id ε n x ∗ lease.lessorWv γlT k [id] ε ∗
        ⌜uint.nat claim ≤ ε ∧ x.t = sint.Z ttl⌝ ∗ lease.ttlRec γlT id (sint.Z ttl) ∗
        (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ ⌜promiseUntilK (τ0 : Rat) ttl ≤ x.E⌝))) $$ [Hre0]
  · iunfold leaseRenewErr
    icases Hre0 with (⟨%h, #HtR0, Hm⟩ | ⟨%e0, #He0, %he0⟩ | ⟨%e0, #He0, %he0⟩)
    · isplitl []
      · ileft; ipureintro; exact h
      isplitl []
      · iintro -; iexact HtR0
      · iintro -; iexact Hm
    · isplitl []
      · iright; ileft; iexists e0; iframe He0; ipureintro; exact he0
      isplitl []
      · iintro %h; rw [he0] at h; cases h
      · iintro %h; rw [he0] at h; cases h
    · isplitl []
      · iright; iright; iexists e0; iframe He0; ipureintro; exact he0
      isplitl []
      · iintro %h; rw [he0] at h; cases h
      · iintro %h; rw [he0] at h; cases h))

set_option hygiene false in
/-- The tail after the (second) `Renew`: `if err != nil { return -1, err }`, then
`if err := s.waitLeaseAckWindow(ctx, claim); err != nil { return -1, lease.ErrNotPrimary }`,
`return ttl, nil` (`Hre : leaseRenewErr rerr`); (#90 pg81) on `nil`, the renewal's mint
(`renewAsPrimary_mint`), the window's post at the caller's `oτ0`. -/
local macro "renew_tail" : tactic => `(tactic| (
  iunfold leaseRenewErr at Hre
  rcases rerr with rei | _
  · (try wp_auto)
    iapply HΦ
    iframe Hctx Hrrd Htok
    icases Hre with (%Hn | Hnp | Hnf)
    · cases Hn
    · iright; ileft; iexact Hnp
    · iright; iright; iexact Hnf
  ihave Hmn := Hmn $$ %rfl
  ihave #HtRn := HtRn $$ %rfl
  wp_auto_lc 3
  wp_apply (hW s E γr et tm w ctx cd claim oτ0 _) $$ [Hctx] as %werr ⟨Hctx, Hwt⟩
  · iframe #; iframe Hctx
  rcases werr with wei | _
  · (try wp_auto)
    iapply HΦ
    iframe Hctx Hrrd Htok
    iright; ileft; iexists eNP; iframe HNP; ipureintro; rfl
  ihave Hwt := Hwt $$ %rfl
  iapply fupd_wp
  imod (renewAsPrimary_mint γr.raft γr.kv γlT id claim ttl oτ0 Hclaim0) $$ Hkv Hpins Hlc1 Hlc2 Hmn Hwt
    with Hpr
  -- (the keep-alive TTL step, 2026-12-21) the TTL record through the claim tie's TTL pin
  ihave ⟨-, #Hpt, -⟩ := Hpins
  imod (ttlKN_of_ttlRec γr.raft γr.kv γlT id ttl) $$ Hkv Hpt HtRn Hlc3 with #Htn
  imodintro
  (try wp_auto)
  iapply HΦ
  iframe Hctx Hrrd Htok
  ileft
  isplitl []
  · ipureintro; rfl
  isplitl []
  · iexact Htn
  · iexact Hpr))

set_option maxHeartbeats 1600000 in
theorem EtcdServer.leaseRenewAsPrimary.wp_proof
    (hF : EtcdServer.leaseFreshRead.spec (GF := GF) (hG := hG))
    (hW : EtcdServer.waitLeaseAckWindow.spec (GF := GF) (hG := hG))
    (hRen : lease.lessor.Renew.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseRenewAsPrimary.spec (GF := GF) (hG := hG) := by
  intro s E γr γl et tm w ctx cd id oτ0 au
  wp_start as ⟨#Hr, #Het, #Htm, #Hlr, #HpoolB, Htok, Hctx, Hrrd, #Hτ⟩
  icases lease.lessorRdPoolB_elim γl $$ HpoolB with ⟨-, %Hbound⟩
  ihave ⟨#Hci, -⟩ := isServerReadM_leasePrimary _ s E γr $$ Hr
  -- (#90 pg81) the KV invariant, for the mint's `Nodup` and promise invariant
  ihave #Hr2 := Hr
  iunfold isServerReadM at Hr2
  icases Hr2 with ⟨%v, #Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HkvU, -⟩
  ihave #Hcore := srvKVInvsM_core s E γr $$ HkvU
  iunfold srvKVCore at Hcore
  icases Hcore with ⟨#Hkv, -⟩
  ihave #Hlp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #Hep : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave ⟨⟨%eNP, #HNP, #HNPe, %HNPl⟩, ⟨%eNF, #HNF, #HNFe, %HNFl⟩⟩ := leaseErrsB $$ Hlp
  ihave #Hlr' := Hlr
  iunfold srvLessorRd at Hlr'
  icases Hlr' with ⟨%lp, #Hlf, -⟩
  (try wp_auto)
  -- `claim := s.leaseClaimMine.Load()`
  wp_apply (srvClaimMine_wp_load s E.γcl) $$ [] as %claim #Htie
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · -- `if claim == 0 { return -1, lease.ErrNotPrimary }`
    (try wp_auto)
    iapply HΦ
    iframe Hctx Hrrd Htok
    iright; ileft; iexists eNP; iframe HNP; ipureintro; rfl
  have Hclaim0 : claim ≠ W64 0 := by
    intro h; apply Hif; first | exact h | (subst h; rfl) | simp [h]
  -- (#90 pg81, ledger pg78 (A)) the own claim's tie: the server's lessor (the field's, by agreement) at the tie's
  -- name `γlT`, its reader pool, its epoch at least the claim, and the server's pins (`srvWPins γr.kv γlT`)
  iunfold claimMineTie at Htie
  icases Htie with (%Hz | ⟨%lpT, %γlT, #HlT, #Hinv, #Hpool, #HcLb, #Hpins⟩)
  · exact absurd Hz Hclaim0
  ihave %HlEq := typedPointsto_agree_wand _ _ _ _ _ $$ Hlf HlT
  have hlpT : lp = lpT := by
    simp only [lease.lessorIface, interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at HlEq
    exact go.intoVal_inj HlEq.2
  subst hlpT
  (try wp_auto)
  -- `ttl, err := s.lessor.Renew(id)`, at the tie's lessor, the caller's send time and the claim
  wp_apply (hRen lp γlT id oτ0 (uint.nat claim)) $$ [Htok] as %ttl %rerr ⟨Htok, Hre0⟩
  · iframe #; iframe Htok; ipureintro; exact Hbound
  renew_split
  (try wp_auto)
  -- `if errorspkg.Is(err, lease.ErrLeaseNotFound)`
  ihave #Hrea := leaseRenewErr_applyErrIs rerr $$ Hlp Hre
  ihave #HT := applyErrIs_tree _ $$ Hrea
  ihave ⟨%S, %M, #Htree, %HS⟩ := HT $$ %(GoInterface.ok eNF)
  have hpt : ptrTarget (GoInterface.ok eNF) := fun tii h => by cases h; exact HNFl.1
  wp_apply hIs S M _ (GoInterface.ok eNF) hpt (HS.2 hpt) $$ [] as %b -
  · iframe #; ipureintro; exact HS.1
  (try wp_auto)
  cases b with
  | false =>
    (try wp_auto)
    renew_tail
  | true =>
    (try wp_auto)
    -- `if _, rerr := s.leaseFreshRead(); rerr != nil { return -1, lease.ErrNotPrimary }`
    wp_apply (hF s E γr et tm _) $$ [Hrrd] as %t0 %ferr ⟨Hrrd, -⟩
    · iframe #; iframe Hrrd
    rcases ferr with fei | _
    · (try wp_auto)
      iapply HΦ
      iframe Hctx Hrrd Htok
      iright; ileft; iexists eNP; iframe HNP; ipureintro; rfl
    (try wp_auto)
    -- `ttl, err = s.lessor.Renew(id)`
    iclear Hre Hrea HT Htree Hmn
    wp_apply (hRen lp γlT id oτ0 (uint.nat claim)) $$ [Htok] as %ttl %rerr ⟨Htok, Hre0⟩
    · iframe #; iframe Htok; ipureintro; exact Hbound
    renew_split
    (try wp_auto)
    renew_tail

end proof

end EtcdGrove
end Perennial
