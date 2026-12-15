/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leasePromote.lean` (lease timing S5 stage
B, #90, 2026-12-06; the first slice, safety): under `leasePrimaryMu`, the lessor's `Promote(D)`
(`lessorOk`, the thread token lent), `D` from the configuration's read-only `LeasePromoteExtension`
(`srvLeaseClaimInv`), the `Store` into `leaseClaimMine`, and the wake-up. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePromoteCall
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__kickLeasePrimary
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__LeasePromoteExtensionOrDefault
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeTie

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

theorem EtcdServer.leasePromote.wp_proofAt (recorded : Bool)
    (hD : config.ServerConfig.LeasePromoteExtensionOrDefault.spec (GF := GF) (hG := hG))
    (hK : EtcdServer.kickLeasePrimary.spec (GF := GF) (hG := hG)) :
    EtcdServer.leasePromote.specAt (GF := GF) (hG := hG) recorded := by
  intro s γk γcl lg on l index γl ε q L mid γa f
  wp_start as ⟨#Hci, #Hcf, #Hlf, #Hlok, Htk, Hep, %Hn0, #Hpool, HLL, #Hev, Hrow⟩
  -- (S5c of the promise ghost, ledger 2026-12-10 pg19) in a revocable deployment, the spend first: the claim's spend
  -- (`claimSpend`, the evidence's) takes the member's row below the claim to the row at it and the claim's promote
  -- record at `γl`
  -- (S5 step 5d, ledger 2026-12-10 pg23) and the server's `Wp` of each live id at the claim (`srvWlp`): the spend's `eo`
  -- record with the evidence's prefix through the claim's entry (`lastIsClaim`, the grant ids distinct, the live list in
  -- its lease table)
  -- (S7c, ruling #84 7602833783 (1)) and `Promote`'s bound `X`: the record's time `τp`, which real time has reached
  -- (`reachedBy_of_lbK`), in a revocable deployment; `0` otherwise
  ihave Hsp : iprop(|={⊤}=> ∃ X : Rat, (lease.reachedBy (GF := GF) X ∨ ⌜X ≤ 0⌝) ∗
      (⌜γk.lm = .revocable⌝ -∗ promoteOutput (GF := GF) recorded γk mid γa (uint.nat index) ∗
        uint.nat index ↪[γk.lt.eo]□ (some γl : Option GName) ∗ promoRecK γk index X γl) ∗
      □ (∀ id : w64, ⌜id ∈ L⌝ -∗ srvWlp (GF := GF) γk γl id (uint.nat index)) ∗
      (⌜¬ γk.lm = .revocable⌝ ∨ promoRecK γk index X γl)) $$ [Hrow]
  · by_cases hlm : γk.lm = .revocable
    · ihave ⟨-, Hr⟩ := Hrow $$ %hlm
      iunfold srvLPEv at Hev
      rw [if_pos hlm]
      icases Hev with ⟨-, #Hcs, %Pc, #HPc, %HP⟩
      imod promoteInput_spend recorded γk mid γa γl f (uint.nat index) $$ [$Hcs $Hr] with ⟨Hr, Hreceipt⟩
      iunfold promoteReceipt at Hreceipt
      icases Hreceipt with ⟨#He, %k, %τp, %hk, #Hpr, #Hlb, #Htie⟩
      have hki : k = index := by word
      subst k
      imod (reachedBy_of_lbK γk ⊤ (fun _ _ => CoPset.mem_full) τp) $$ Htie Hlb with #Hrb
      imodintro
      iexists τp
      isplitr
      · ileft; iexact Hrb
      isplitl [Hr]
      · iintro -
        iframe Hr He Hpr
      isplitr
      · imodintro
        iintro %id %hid
        iunfold srvWlp
        rw [if_pos hlm]
        iunfold srvWp
        iframe He
        iexists Pc
        iframe HPc
        ipureintro
        exact ⟨HP.1, HP.2.2 id hid, HP.2.1⟩
      iright; iexact Hpr
    · imodintro
      iexists 0
      isplitr
      · iright; ipureintro; exact Rat.le_refl
      isplitl []
      · iintro %h
        exact absurd h hlm
      isplitr
      · imodintro
        iintro %id %hid
        iunfold srvWlp
        rw [if_neg hlm]
        ipureintro; trivial
      ileft; ipureintro; exact hlm
  imod Hsp with ⟨%X, #HX, Hsp, #HWl, #HPr⟩
  -- (5d) `Promote`'s payload: `Wp` of each live id at the claim, through the server's pins (`lessorEpoch`'s)
  iunfold lessorEpoch at Hep
  icases Hep with ⟨%lp0, %Hlp0, #Hinv0, Heh0, #Hpins0⟩
  ihave #HWp : iprop([∗list] id ∈ L, □ lease.lessorWp (GF := GF) γl id (uint.nat index)) $$ []
  · iapply (srvWPins_wpL γk γl (uint.nat index) L)
    isplitr
    · iexact Hpins0
    imodintro
    iexact HWl
  -- (#90 pg86, W4) `Promote`'s start pin's fact: the claim's promotion record through the server's pins
  ihave #HWs := srvWPins_promoStart γk γl index X $$ [$Hpins0 $HPr]
  ihave Hep : iprop(lessorEpoch (GF := GF) γk l γl ε) $$ [Heh0]
  · iunfold lessorEpoch
    iexists lp0
    iframe Hinv0 Heh0 Hpins0
    ipureintro; exact Hlp0
  -- (#90 r47) the promotion is to the claim itself
  have Hn : ε < uint.nat index ∧ uint.nat index ≤ uint.nat index := ⟨Hn0, Nat.le_refl _⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hci' := Hci
  iunfold srvLeaseClaimInv at Hci'
  icases Hci' with ⟨-, #Hmu, %x, #Hx, %Hxok⟩
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, #HPromote, -, -⟩
  subst Hli
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hsync $Hmu] as ⟨Hlk, -⟩
  (try wp_auto)
  wp_apply (hD _ x)
  · iframe #
  (try wp_auto)
  ihave #HP := HPromote $$ %(config.leaseD x) %γl %ε %(uint.nat index) %q %L %X
  -- (#90 pg91, ledger pg90 U3) the start pin's fact at the lessor's `D`, `config.leaseD x`'s (`srvLeaseClaimInv`)
  ihave #HWsD : iprop(□ (∀ τs : Rat, ∀ ms : Int, lease.epochRec (GF := GF) γl (uint.nat index) τs ms
      (sint.Z (config.leaseD x)) -∗ ⌜X ≤ τs⌝ -∗ lease.lessorWs γl (uint.nat index))) $$ []
  · rw [Hxok.2]; iexact HWs
  wp_apply HP $$ [$Htk $Hep $HLL] as ⟨Htk, Hep, HLL, Hrec⟩
  · iframe HWp HX HWsD
    isplitr
    · ipureintro; exact Hn.1
    ipureintro; exact config.leaseD_range x Hxok.1
  (try wp_auto)
  -- (#90 r46) the claim stored is tied to the lessor's epoch: `Promote` raised it to `index`
  iunfold lessorEpoch at Hep
  icases Hep with ⟨%lp, %Hlp, #Hinv, Heh, #Hpins⟩
  ihave ⟨Heh, #Hlb⟩ := lease.epochHalf_lb γl (uint.nat index) (uint.nat index) Hn.2 $$ Heh
  ihave #Htie : claimMineTie (GF := GF) γk s index $$ []
  · iunfold claimMineTie
    iright
    iexists lp, γl
    rw [← Hlp]
    -- (#90 pg80, ledger pg78 (A)) with the server's pins, `lessorEpoch`'s
    iframe Hlf Hinv Hpool Hlb Hpins
  wp_apply (srvClaimMine_wp_store s γcl index) $$ []
  · iframe #
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock _ _ iprop(True) $$ [$Hsync $Hmu $Hlk]
  (try wp_auto)
  wp_apply hK s γk
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe Htk HLL
  isplitl [Heh]
  · iunfold lessorEpoch
    iexists lp
    iframe Hinv Heh Hpins
    ipureintro; exact Hlp
  iintro %hlm
  ihave ⟨Hr, #He, #Hpr⟩ := Hsp $$ %hlm
  iframe Hr He
  iexists X
  iframe Hpr
  iexact Hrec

theorem EtcdServer.leasePromote.wp_proof
    (hD : config.ServerConfig.LeasePromoteExtensionOrDefault.spec (GF := GF) (hG := hG))
    (hK : EtcdServer.kickLeasePrimary.spec (GF := GF) (hG := hG)) :
    EtcdServer.leasePromote.spec (GF := GF) (hG := hG) :=
  EtcdServer.leasePromote.wp_proofAt false hD hK

end proof

end EtcdGrove
end Perennial
