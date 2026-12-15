/- Lean-first (no Rocq counterpart).

**The auth-on view's lease checks, and its `Lease/LeaseLeases` entry** (#84 part 2, AO2 group 4a, `notes/p2-AO.md` §1
and "AO2 group 4a").

**The lease check at the view** (`leaseCheckV`): `leaseCheckFrom` at the member's auth slot `Γ.au mid`, its principal
bound by the log instead of by the member's issue record (`principalBindV`: `hdrBindV` without its empty-user arm, as
`principalBound` is `hdrBoundT` without it). It is what the dist lease axioms' `leaseCheckD` is in the client's terms:
`leaseCheckD_of_V` turns its binding into `P = some info.Username'` at an attempt's token fact (`principal_of_bindV`,
`userOk_of_bindV`'s argument without its empty-user case). On a reply, `leaseCheckV_M` uses
`principalBindV_of_T` to rule out TLS and bind each positive-index token using `R1Upd`.

**`Lease/LeaseLeases`** (`etcdLeaseLeasesSpecVOn Γ mid`): the member's `client.etcdLeaseLeasesSpecMdW` at the view's
names (the auth mode `.on (Γ.au mid)`), its check `leaseCheckV`, the reply's content `True`. Both directions:

- `etcdLeaseLeasesSpecVOn_M` (server): under `memberWV`, a member whose auth mode is `.on (Γ.au mid)` meets its own spec
  (`etcd_leaseLeasesHandlerOk`'s) from the entry's caller, at any lessor `γl` given the member's own lower bound of it
  (#84 7728922654, 2026-12-15: the entry names no lessor; until then at `γl = Γ.ls mid`, with the caller's bound).
- `etcdLeaseLeasesSpecVOn_D` (client): `Lease_LeasesOn_dist`'s premise (`authPubLbM n₀`) and an attempt's
  token fact give the entry's precondition; its reply gives the axiom's post (`leasesPostD`).

**`Lease/LeaseTimeToLive`** (`etcdLeaseTTLSpecVOn Γ mid`, #84 part 2 TTL, 2026-12-07): the same for
`client.etcdLeaseTTLSpecMdW` (the TTL row's fact dropped), both directions: `etcdLeaseTTLSpecVOn_M`, and
`etcdLeaseTTLSpecVOn_D` to `Lease_TimeToLiveOn_dist`'s post (`ttlPostD`), with keys the reply's keys' check too.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnRange
public import Proof.go_etcd_io.etcd.client.v3.LeaseSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section lease
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The view's vocabulary -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-! ## The lease check: both directions -/

/-- The reply update binds the member's principal at the view's committed log. -/
theorem principalBindV_of_T (T : IProp GF) (γa : auth.AuthNames) (cl : Option Cluster) (tok : Option GoString)
    (u : GoString) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ∗
        ((∃ token : GoString, ⌜tok = some token⌝ ∗ auth.tokOk (.on γa) token u) ∨ T) ⊢
      |={⊤}=> principalBindV cl tok u := by
  unfold principalBindV R1Upd
  simp only [auth.tokOk]
  iintro ⟨⟨#HT, #HR⟩, (⟨%tk, %ht, #Hk⟩ | HTt)⟩
  · ihave %Hsh := auth.tokIssued_shape γa tk u $$ Hk
    by_cases hpos : auth.tokIdxPos tk
    · imod HR $$ %⊤ %tk %u %CoPset.subseteq_top Hk %hpos with #Hc
      imodintro; iexists tk
      isplitr
      · ipureintro; exact ht
      iright; iexact Hc
    imodintro; iexists tk
    isplitr
    · ipureintro; exact ht
    ileft; ipureintro; exact ⟨Hsh, hpos⟩
  · iexfalso; iapply HT $$ HTt

/-- **A member's passed lease check gives the view's**, at a member whose auth mode is `.on γa`. -/
theorem leaseCheckV_M (T : IProp GF) (E : apply.AEnv GF) (γa : auth.AuthNames) (hM : E.authMode = .on γa)
    (cl : Option Cluster) (tok : Option GoString) (n : Nat) (K : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ∗ leaseCheckFrom T E tok n K ⊢
      |={⊤}=> leaseCheckV γa cl tok n K := by
  have hon : E.authOn = true := by unfold apply.AEnv.authOn; rw [hM]; rfl
  unfold leaseCheckFrom leaseCheckV adminVerdictFrom
  rw [hM]
  iintro ⟨#HW, (H | ⟨%info, #Hb, Hk⟩)⟩
  · imodintro; ileft; iexact H
  ihave Hpb := Hb $$ %hon
  iunfold principalBound at Hpb
  imod principalBindV_of_T T γa cl tok info.Username' $$ [$HW $Hpb] with #Hbind
  imodintro; iright; iexists info; iframe Hbind Hk

/-- **An attempt's token fact fixes a bound principal's user** (`userOk_of_bindV`'s argument; no empty user here). -/
theorem principal_of_bindV (cl : Option Cluster) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (tok : Option GoString) (u : GoString) :
    tokAttV (GF := GF) cl P om tok ∗ principalBindV cl tok u ⊢ (⌜P = some u⌝ : IProp GF) := by
  unfold tokAttV principalBindV userTokP
  iintro ⟨Ha, ⟨%tk, %htk, Hb⟩⟩
  icases Ha with (⟨%t, %ht, %u', %hPu, #HL⟩ | %ht)
  · ihave %Hs := tokShape_of_tokCmtV cl t u' $$ HL
    rw [auth.tokShape_trimBearer t Hs, htk] at ht
    obtain rfl := Option.some.inj ht
    icases Hb with (%Hn | #Hb)
    · ihave %Hp := tokIdxPos_of_tokCmtV cl tk u' $$ HL
      exact absurd Hp Hn.2
    · ihave %Heq := tokCmtV_agree cl tk u u' $$ [Hb HL]
      · iframe Hb HL
      ipureintro; rw [Heq]; exact hPu
  · rw [htk] at ht
    obtain ⟨-, hns⟩ := mdTokenOf_outTokOk P om ho tk ht.symm
    icases Hb with (%Hn | #Hb)
    · exact absurd Hn.1 hns
    · ihave %Hs := tokShape_of_tokCmtV cl tk u $$ Hb
      exact absurd Hs hns

/-- **The view's lease check is `authd`'s** (`leaseCheckD`), at an attempt's token fact. -/
theorem leaseCheckD_of_V (γa : auth.AuthNames) (cl : Option Cluster) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (tok : Option GoString) (n : Nat)
    (K : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) :
    tokAttV cl P om tok ∗ leaseCheckV γa cl tok n K ⊢ leaseCheckD γa P n K := by
  unfold leaseCheckV leaseCheckD
  iintro ⟨#Ha, (H | ⟨%info, #Hb, Hk⟩)⟩
  · ileft; iexact H
  · iright
    iexists info
    ihave %Hp := principal_of_bindV cl P om ho tok info.Username' $$ [Ha Hb]
    · iframe Ha Hb
    isplitr
    · ipureintro; exact Hp
    iexact Hk

/-! ## `Lease/LeaseLeases` -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-- **A view check passes with any content dropped** (#84 7728922654: the lease entries' replies carry `True`). -/
theorem leaseCheckV_true (γa : auth.AuthNames) (cl : Option Cluster) (tok : Option GoString) (n : Nat)
    (K : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) :
    leaseCheckV (GF := GF) γa cl tok n K ⊢ leaseCheckV γa cl tok n (fun _ => iprop(True)) := by
  unfold leaseCheckV
  iintro (H | ⟨%info, Hb, Hk⟩)
  · ileft; iexact H
  · iright
    iexists info
    iframe Hb
    icases Hk with (Ha | -)
    · ileft; iexact Ha
    · iright; itrivial

/-- **Server side of `LeaseLeases`**: a caller of the entry meets the member's spec, at a member whose auth mode is
`.on (Γ.au mid)`, at any lessor `γl` of which the member has a lower bound (since #84 7728922654, 2026-12-15, the entry
names no lessor: the member's own bound replaces the caller's, `lease.lessorLb_get`). -/
theorem etcdLeaseLeasesSpecVOn_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (γl : GName) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (m : Nat) :
    ∀ md u Φ Ψe, memberWV T Γ mid ∗ lease.lessorLb γl m ∗ etcdLeaseLeasesSpecVOn Γ mid md u Φ Ψe ⊢
      etcdLeaseLeasesSpecMdW T E γl md u (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md u Φ Ψe
  unfold etcdLeaseLeasesSpecVOn etcdLeaseLeasesSpecMdW
  rw [hM]
  iintro ⟨#HM, #Hm, #HΨe, %n, #Hn, Hk⟩
  isplitr
  · iexact HΨe
  iexists n, m
  iframe Hn Hm
  iintro %r %Hnd ⟨%i, %hi, #Hids, Hc⟩
  imod leaseCheckV_M T E (Γ.au mid) hM Γ.cl _ n _ $$ [$HM $Hc] with Hc
  imodintro; iapply Hk $$ %r %Hnd
  iapply leaseCheckV_true $$ Hc

/-- **The `authd` leases post at member `mid`** (`Lease_LeasesOn_dist`'s, at the reply's model). -/
def leasesPostD (Γ : DistView) (mid : w64) (P : Option GoString) (n₀ : Nat) (_r : LeaseLeasesRespM) :
    IProp GF :=
  iprop(∃ n : Nat, ⌜n₀ ≤ n⌝ ∗ auth.authPubLbM (.on (Γ.au mid)) n ∗
    leaseCheckD (Γ.au mid) P n (fun _ => iprop(True)))

/-- **Client side of `LeaseLeases`**: `Lease_LeasesOn_dist`'s premises and an attempt's token fact give the entry's
precondition at member `mid`; its reply gives the axiom's post there. -/
theorem etcdLeaseLeasesSpecVOn_D (Γ : DistView) (mid : w64) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (n₀ : Nat) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ auth.authPubLbM (.on (Γ.au mid)) n₀ ⊢
      etcdLeaseLeasesSpecVOn Γ mid md () (leasesPostD Γ mid P n₀) Ψe := by
  unfold etcdLeaseLeasesSpecVOn
  iintro ⟨#HΨe, #Ha, #Hn⟩
  isplitr
  · iexact HΨe
  iexists n₀
  iframe Hn
  iintro %r %Hnd Hc
  unfold leasesPostD
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
  iframe Ha Hc

/-! ## `Lease/LeaseTimeToLive` (#84 part 2 TTL, 2026-12-07) -/

/-- **Server side of `LeaseTimeToLive`**: a caller of the entry meets the member's spec, at a member whose auth mode is
`.on (Γ.au mid)`, at any TTL row `R` (the entry drops its fact) and any lessor `γl` of which the member has a lower
bound (as `etcdLeaseLeasesSpecVOn_M`). -/
theorem etcdLeaseTTLSpecVOn_M (T R : IProp GF) [Persistent T] (E : apply.AEnv GF) (γl : GName) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (m : Nat) :
    ∀ md req Φ Ψe, memberWV T Γ mid ∗ lease.lessorLb γl m ∗ etcdLeaseTTLSpecVOn Γ mid md req Φ Ψe ⊢
      etcdLeaseTTLSpecMdW T R E γl md req (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md req Φ Ψe
  obtain ⟨id, b⟩ := req
  unfold etcdLeaseTTLSpecVOn etcdLeaseTTLSpecMdW
  rw [hM]
  iintro ⟨#HM, #Hm, #HΨe, %n, #Hn, Hk⟩
  isplitr
  · iexact HΨe
  iexists n, m
  iframe Hn Hm
  iintro %r %Hid - Hc Hkv
  imod leaseCheckV_M T E (Γ.au mid) hM Γ.cl _ n _ $$ [$HM $Hc] with Hc
  ihave Hc := leaseCheckV_true _ _ _ _ _ $$ Hc
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    imodintro; iapply Hk $$ %r %Hid Hc Hkv
  · simp only [↓reduceIte]
    imod leaseCheckV_M T E (Γ.au mid) hM Γ.cl _ n _ $$ [$HM $Hkv] with Hkv
    imodintro; iapply Hk $$ %r %Hid Hc Hkv

/-- **The `authd` TTL post at member `mid`** (`Lease_TimeToLiveOn_dist`'s, at the reply's model and the request
`(id, keys)`: `keys` is the options' `leaseKeysFold gs false`). -/
def ttlPostD (Γ : DistView) (mid : w64) (P : Option GoString) (n₀ : Nat) (req : w64 × Bool)
    (r : LeaseTTLRespM) : IProp GF :=
  iprop(⌜r.id = req.1⌝ ∗ ∃ n : Nat, ⌜n₀ ≤ n⌝ ∗ auth.authPubLbM (.on (Γ.au mid)) n ∗
    leaseCheckD (Γ.au mid) P n
      (fun info => if req.2 then iprop(True) else iprop(⌜P = some info.Username'⌝)) ∗
    (if req.2 then leaseCheckD (Γ.au mid) P n
        (fun info => [∗list] k ∈ r.keys,
          auth.permVerdictFrom (.on (Γ.au mid)) n info k [] .read GoInterface.nil)
     else iprop(True)))

/-- **Client side of `LeaseTimeToLive`**: `Lease_TimeToLiveOn_dist`'s premises and an attempt's token fact give the
entry's precondition at member `mid`; its reply gives the axiom's post there (`ttlPostD`). -/
theorem etcdLeaseTTLSpecVOn_D (Γ : DistView) (mid : w64) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (md : GrpcMd) (n₀ : Nat) (req : w64 × Bool) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ auth.authPubLbM (.on (Γ.au mid)) n₀ ⊢
      etcdLeaseTTLSpecVOn Γ mid md req (ttlPostD Γ mid P n₀ req) Ψe := by
  obtain ⟨id, b⟩ := req
  unfold etcdLeaseTTLSpecVOn ttlPostD
  iintro ⟨#HΨe, #Ha, #Hn⟩
  isplitr
  · iexact HΨe
  iexists n₀
  iframe Hn
  iintro %r %Hid Hc Hkv
  isplitr
  · ipureintro; exact Hid
  iexists n₀
  iframe Hn
  isplitr
  · ipureintro; exact Nat.le_refl _
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl [Hc]
    · -- no keys: the check's binding is the principal (`requireAuthInfo`'s condition)
      unfold leaseCheckV leaseCheckD
      icases Hc with (H | ⟨%info, #Hb, -⟩)
      · ileft; iexact H
      · iright
        iexists info
        ihave %Hp := principal_of_bindV Γ.cl P om ho _ info.Username' $$ [Ha Hb]
        · iframe Ha Hb
        isplitr
        · ipureintro; exact Hp
        iright; ipureintro; exact Hp
    · itrivial
  · simp only [↓reduceIte]
    isplitl [Hc]
    · iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
      iframe Ha Hc
    · iapply (leaseCheckD_of_V (Γ.au mid) Γ.cl P om ho _ n₀ _)
      iframe Ha Hkv

end lease

end authon
end etcd_dist
end EtcdGrove
end Perennial
