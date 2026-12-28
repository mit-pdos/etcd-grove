/- The proof of `RunLeasing` (`Spec/.../client/RunLeasing.lean`): over the specs of what it calls, and what the deployed
client gives a leasing KV (`leasingClientLaw`). Lean-first (no Rocq counterpart).

The KV half of `locksShare` becomes the invariant `kmInvR γ (leaseR ℓ)`: every lease record under `"le/"` has a lease, and
each key `"ld/<l>/<r>"` has one holder. Both leasing KVs commit by its right; the holder of a key and its tokens go to the
one round that uses it. The rounds' wait group is `sync.join`, whose count `loops` bounds. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeasing
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leasingRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Spec.go_etcd_io.etcd.client.v3.leasing.NewKV
public import Spec.go_etcd_io.etcd.client.v3.concurrency.WithTTL
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeasingKeys
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.raft.v3.FrameH
public import Perennial.Proof.sync.WaitGroupJoin
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client leasing concurrency go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

private instance leasingOpt_persistent (f : GoFunc) (g : SessionOpts → SessionOpts) :
    Persistent (sessionOptSpec (GF := GF) f g) := by
  unfold sessionOptSpec; infer_instance

private theorem leasingOpts (sl : GoSlice) (f : GoFunc) (g : SessionOpts → SessionOpts) :
    sl ↦*□ [f] ∗ sessionOptSpec f g ⊢ sessOptsAt (GF := GF) sl [g] := by
  iintro ⟨#Hsl, #Hf⟩
  iunfold sessOptsAt
  iexists [f]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %f' %g' %Hfi %Hgi
  rcases i with _ | i
  · simp at Hfi Hgi; subst Hfi; subst Hgi; iexact Hf
  · simp at Hfi

private theorem etcdReached_of_km (γ : KMNames) (r : w64) :
    kmReachedAt (GF := GF) γ r ⊢ etcdReached (EM := etcdModelOfKV γ) r := by
  unfold etcdReached
  iintro #H
  iright
  iexists r
  isplitr
  · ipureintro; exact Int.le_refl _
  iintro !>
  iExactEq H; rfl

private theorem leasingOpen_halve (γ : LeasingNames) (q : Qp) :
    leasingOpen (GF := GF) γ q ⊢ leasingOpen γ q.half ∗ leasingOpen γ q.half := by
  unfold leasingOpen
  have h := (ghostVar_fractional (GF := GF) γ.op ()).fractional q.half q.half
  rw [Qp.half_add_half] at h
  exact h.1

/-- **What a client of the deployed cluster gives the workload**, over the invariant of the leasing protocol: the KV,
watcher and leases of a leasing KV, whose transactions go by the ledger's right; and the check's reads. -/
abbrev leasingClientLaw : Prop :=
  ∀ [_π : NetProtoGS] (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF) (Γ : DistView) (γ : KMNames)
    (ℓ : LeaseLedger) (osl : GoSlice),
  letI : EtcdModel GF := etcdModelOfKV γ
  γ.kv = Γ.kv → Γ.auth = false → Γ.kv.lm = .revocable → (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) → eps ≠ [] →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  γ.W = leasingLog lwPfx → ℓ.pfx = lwPfx → (∀ k ∈ ℓ.keys, LeasingDataKey lwPfx k) →
  (isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
    auth.modeTag t .off ∗ kmInvR γ (leaseR ℓ) ∗ kmReachedAt γ (W64 1) ∗ sessOptsAt osl [withTTLM (W64 2)] ⊢
    isLeasingEtcdClient cl osl lwPfx (ledgerRight ℓ lwTxn) ∗ ∀ k, lwReader cl k)

set_option hygiene false in
local macro "leasingEnd" : tactic => `(tactic| (
  wp_apply wp_ended as %r -
  (try wp_auto)))

set_option maxHeartbeats 6400000 in
theorem RunLeasing.wp_proof
    (wp_new : newClient.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (hNewKV : ∀ [EtcdModel GF], NewKV.spec (GF := GF) (hG := hG))
    (hTTL : ∀ [EtcdModel GF], concurrency.WithTTL.spec (GF := GF) (hG := hG))
    (hRound : leasingRound.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG))
    (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (hClient : leasingClientLaw (GF := GF) (hG := hG)) :
    RunLeasing.spec (GF := GF) (hG := hG) := by
  intro π eps addrs loops rounds hV htb hpl hAs hlo
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨htb⟩
  have htb' : threadBound GF ≤ 2 ^ 30 := Nat.le_trans htb (by decide)
  wp_start as ⟨Hlt, #Heps, Hsh⟩
  iunfold locksShare at Hsh
  icases Hsh with ⟨%Γ, %σ, %γs, %Hview, #Hms, #Hh, Hkv⟩
  obtain ⟨hauth, hlm, hinj, hc, hσ⟩ := Hview
  ihave #Pcon : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.leasing $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  -- the invariant of the lease records and the keys' holders
  obtain ⟨L, hL⟩ : ∃ L : Nat, L = (sint.Z loops).toNat := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Nat, R = (sint.Z rounds).toNat := ⟨_, rfl⟩
  have hL63 : L ≤ 2 ^ 63 := by word
  have hR63 : R ≤ 2 ^ 63 := by word
  have hnd := ldKeys_nodup hL63 hR63
  have hdata : ∀ k ∈ ldKeys L R, LeasingDataKey lwPfx k := by
    intro k hk; obtain ⟨l, -, r, -, rfl⟩ := ldKeys_mem.1 hk; exact ldKey_data l r
  imod (leaseR_alloc (GF := GF) lwPfx (ldKeys L R) hnd hdata σ.changes) with ⟨%ℓ, %hℓ, HR, Hhold⟩
  imod (kmInvR_alloc_half Γ.kv γs σ (leasingLog lwPfx) (leaseR ℓ) (by rw [hc]; exact leasingLog_init lwPfx) hσ)
    $$ [$Hh $Hkv $HR] with ⟨%γ, %Hγ, #Hinv, #Hlb⟩
  letI : EtcdModel GF := etcdModelOfKV γ
  ihave #Hcch := closedChInit_of_init $$ Plea
  ihave #H1 : kmReachedAt (GF := GF) γ (W64 1) $$ []
  · unfold kmReachedAt
    iexists σ.changes
    iframe Hlb
    ipureintro; rw [hc]; decide
  imod (auth.modeTag_alloc (GF := GF) auth.AuthMode.off) with ⟨%tg, #Htg⟩
  have V := Classical.choice hV
  have hkd : ∀ k ∈ ℓ.keys, LeasingDataKey lwPfx k := by rw [hℓ.2]; exact hdata
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- the owner's client
  wp_apply (wp_new eps addrs (tableWEnv Γ addrs tg V) htb' hpl) $$ [$Hlt $Heps] as %cl1 %e1 ⟨Hlt, Hcl⟩
  icases Hcl with (⟨%He1, #Hnc1, -, #Hnp1, -⟩ | %Hf1)
  rotate_left
  · cases e1 with
    | nil => exact absurd rfl Hf1.1
    | ok ei =>
      (try wp_auto)
      leasingEnd
      iapply HΦ; iframe Hlt
  subst He1
  ihave #Hcore1 := isNewClient_close cl1 addrs _ $$ Hnc1
  (try wp_auto)
  -- the other client
  wp_apply (wp_new eps addrs (tableWEnv Γ addrs tg V) htb' hpl) $$ [$Hlt $Heps] as %cl2 %e2 ⟨Hlt, Hcl⟩
  icases Hcl with (⟨%He2, #Hnc2, -, #Hnp2, -⟩ | %Hf2)
  rotate_left
  · cases e2 with
    | nil => exact absurd rfl Hf2.1
    | ok ei =>
      (try wp_auto)
      leasingEnd
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      iapply HΦ; iframe Hlt
  subst He2
  ihave #Hcore2 := isNewClient_close cl2 addrs _ $$ Hnc2
  (try wp_auto)
  -- the owner's leasing KV
  wp_apply hTTL $$ [$Pcon] as %f1 #Hf1
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) [f1]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  ipersist Hsl1
  (try wp_auto)
  ihave #Ho1 := leasingOpts _ f1 _ $$ [$Hsl1 $Hf1]
  ihave #Hboth1 := hClient cl1 addrs tg V Γ γ ℓ _ Hγ.1 hauth hlm hinj hpl.1 hAs Hγ.2 hℓ.1 hkd
    $$ [$Hnc1 $Hnp1 $Hms $Htg $Hinv $H1 $Ho1]
  · iPkgInit
  icases Hboth1 with ⟨#Hl1, #Hrd⟩
  wp_apply (hNewKV cl1 lwPfx _ (ldKeys L R) (ledgerRight ℓ lwTxn)) $$ [] as %k1 %cf1 %e1 Hr1
  · iframe #
    ipureintro; exact ⟨by decide, by decide, hnd⟩
  iunfold newKVResult at Hr1
  icases Hr1 with ⟨%o1, %γ1, %hk1, #Hkv1, #Hc1, Hopen, %hks1, Ht1, -, He1⟩
  subst hk1
  (try wp_auto)
  icases He1 with (%He1 | ⟨%He1, -⟩)
  · cases e1 with
    | nil => exact absurd rfl He1
    | ok ei =>
      (try wp_auto)
      leasingEnd
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      wp_apply wp_Close as %ce' -
      · iframe #
      (try wp_auto)
      iapply HΦ; iframe Hlt
  subst He1
  (try wp_auto)
  -- the other leasing KV
  wp_apply hTTL $$ [$Pcon] as %f2 #Hf2
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) [f2]
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl2, -⟩
  ipersist Hsl2
  (try wp_auto)
  ihave #Ho2 := leasingOpts _ f2 _ $$ [$Hsl2 $Hf2]
  ihave #Hboth2 := hClient cl2 addrs tg V Γ γ ℓ _ Hγ.1 hauth hlm hinj hpl.1 hAs Hγ.2 hℓ.1 hkd
    $$ [$Hnc2 $Hnp2 $Hms $Htg $Hinv $H1 $Ho2]
  · iPkgInit
  icases Hboth2 with ⟨#Hl2, -⟩
  wp_apply (hNewKV cl2 lwPfx _ (ldKeys L R) (ledgerRight ℓ lwTxn)) $$ [] as %k2 %cf2 %e2 Hr2
  · iframe #
    ipureintro; exact ⟨by decide, by decide, hnd⟩
  iunfold newKVResult at Hr2
  icases Hr2 with ⟨%o2, %γ2, %hk2, #Hkv2, #Hc2, -, %hks2, Ht2, -, He2⟩
  subst hk2
  (try wp_auto)
  icases He2 with (%He2 | ⟨%He2, -⟩)
  · cases e2 with
    | nil => exact absurd rfl He2
    | ok ei =>
      (try wp_auto)
      leasingEnd
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      wp_apply wp_Close as %ce' -
      · iframe #
      (try wp_auto)
      iapply HΦ; iframe Hlt
  subst He2
  (try wp_auto)
  -- the keys, dealt to the loops and rounds
  ihave Hitems := lwItems_deal ℓ γ1 γ2 L R hL63 hR63 hks1 hks2 $$ [Hhold Ht1 Ht2]
  · rw [show σ.changes.length = 1 by rw [hc]; rfl]
    iframe Hhold Ht1 Ht2
    iapply etcdReached_of_km $$ H1
  imod isLeasingCount_alloc «$r0_ptr» ⊤ $$ «$r0» with #Hcnt
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
  imod sync.join.init wg_ptr γwg $$ Hwg with Hwg
  ipersist cli
  ipersist owner
  ipersist other
  ipersist cnt
  ipersist rounds
  ihave IL : (∃ (lp : Loc) (l : w64) (m : w32) (P : IProp GF) (q : Qp),
      "Hit" ∷ «$iter_l_ptr» ↦ lp ∗ "Hlp" ∷ lp ↦ l ∗ "Hlt" ∷ levelTok 0 ∗ "Hopen" ∷ leasingOpen γ1 q ∗
      "Hwg" ∷ sync.join.ownAdder wg_ptr m P ∗
      "Hitems" ∷ ([∗list] l' ∈ List.range' (sint.Z l).toNat (L - (sint.Z l).toNat),
        [∗list] r ∈ List.range' 0 R, lwItem (GF := GF) ℓ γ1 γ2 (ldKey l' r)) ∗
      "%Hl" ∷ ⌜0 ≤ sint.Z l ∧ sint.Z m = sint.Z l ∧ (sint.Z l ≤ sint.Z loops ∨ sint.Z l = 0)⌝ : IProp GF)
      $$ [«$iter_l» l Hlt Hopen Hwg Hitems]
  · iexists l_ptr, W64 0, W32 0, _, _
    simp only [named]
    iframe «$iter_l» l Hlt Hopen Hwg
    isplitl [Hitems]
    · rw [show (sint.Z (W64 0)).toNat = 0 from by decide, Nat.sub_zero]; iexact Hitems
    ipureintro; exact ⟨by decide, by decide, Or.inr (by decide)⟩
  wp_for IL
  wp_if_destruct
  · -- one loop's goroutine
    have hlt : sint.Z l < sint.Z loops := by first | assumption | omega
    have hlL : (sint.Z l).toNat < L := by omega
    rw [show L - (sint.Z l).toNat = (L - ((sint.Z l).toNat + 1)) + 1 by omega, List.range'_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hitems with ⟨Hrow, Hitems⟩
    (try wp_auto)
    wp_apply (sync.join.WaitGroup.wp_Add_of wp_Add iprop(True) wg_ptr P m) $$ [Hwg] as ⟨Hwg, Hdone⟩
    · iframe Hwg; ipureintro; omega
    ipersist Hlp
    ihave ⟨Hop1, Hopen⟩ := leasingOpen_halve γ1 q $$ Hopen
    (try wp_auto)
    wp_apply wp_fork_tok_body $$ [Hdone Hrow Hop1]
    · iintro Htok
      (try wp_auto)
      ihave IR : (∃ (r : w64),
          "r" ∷ r_ptr ↦ r ∗ "Htok" ∷ threadTok ∗ "Hop1" ∷ leasingOpen γ1 q.half ∗
          "Hrow" ∷ ([∗list] r' ∈ List.range' (sint.Z r).toNat (R - (sint.Z r).toNat),
            lwItem (GF := GF) ℓ γ1 γ2 (ldKey (sint.Z l).toNat r')) ∗
          "%Hr" ∷ ⌜0 ≤ sint.Z r⌝ : IProp GF) $$ [r Htok Hop1 Hrow]
      · iexists W64 0
        simp only [named]
        iframe r Htok Hop1
        isplitl [Hrow]
        · rw [show (sint.Z (W64 0)).toNat = 0 from by decide, Nat.sub_zero]; iexact Hrow
        ipureintro; decide
      wp_for IR
      wp_if_destruct
      · have hrt : sint.Z r < sint.Z rounds := by first | assumption | omega
        have hrR : (sint.Z r).toNat < R := by omega
        rw [show R - (sint.Z r).toNat = (R - ((sint.Z r).toNat + 1)) + 1 by omega, List.range'_succ]
        icases BigSepL.bigSepL_cons.1 $$ Hrow with ⟨Hitem, Hrow⟩
        (try wp_auto)
        wp_apply wp_Itoa as %s1 %Hs1
        (try wp_auto)
        wp_apply wp_Itoa as %s2 %Hs2
        (try wp_auto)
        have hkey : go!"ld/" ++ s1 ++ go!"/" ++ s2 = ldKey (sint.Z l).toNat (sint.Z r).toNat := by
          rw [Hs1, Hs2, show fmtInt l (W64 10) = _ from ldNum_of Hl.1, show fmtInt r (W64 10) = _ from ldNum_of Hr]; rfl
        have hmem : ldKey (sint.Z l).toNat (sint.Z r).toNat ∈ ldKeys L R := ldKeys_mem.2 ⟨_, hlL, _, hrR, rfl⟩
        iunfold lwItem at Hitem
        icases Hitem with ⟨Hh, Hown, Ht2⟩
        rw [← hkey]
        wp_apply (hRound γ ℓ cl1 o1 o2 γ1 γ2 (go!"ld/" ++ s1 ++ go!"/" ++ s2) «$r0_ptr» 1 (fun _ => none) q.half hAs hℓ.1
            (by rw [Hγ.2]; exact fun _ h => h.1) hkd (by rw [hkey]; exact ldKey_data _ _)
            (by rw [hkey]; exact ldKey_len _ _) (by rw [hks1, hkey]; exact hmem) (by rw [hks2, hkey]; exact hmem) rfl)
          $$ [Htok Hop1 Hh Hown Ht2] as ⟨Htok, Hop1⟩
        · iframe Htok Hop1 Hh Hown Ht2
          iframe #
          iapply Hrd
        (try wp_auto)
        wp_for_post
        iframe Hdone
        iexists (r + W64 1)
        have hr1 : (sint.Z (r + W64 1)).toNat = (sint.Z r).toNat + 1 := by word
        rw [hr1]
        iframe r Htok Hop1 Hrow
        ipureintro; word
      have hx : ¬ (sint.Z r < sint.Z rounds) := by first | assumption | omega
      (try simp only [hx, _root_.decide_false, _root_.decide_true, ↓reduceIte])
      (try wp_auto)
      wp_apply (sync.join.WaitGroup.wp_Done_of wp_Done iprop(True) wg_ptr) $$ [Hdone]
      · iframe Hdone
      (try wp_auto)
      iframe Htok
      try itrivial
    (try wp_auto)
    wp_for_post
    iframe HΦ «$res0» loops defer
    iexists l_ptr, (l + W64 1), (m + W32 1), _, _
    have hl1 : (sint.Z (l + W64 1)).toNat = (sint.Z l).toNat + 1 := by word
    rw [hl1]
    iframe Hit l Hlt Hopen Hwg Hitems
    ipureintro
    refine ⟨by word, by word, Or.inl (by word)⟩
  have hx : ¬ (sint.Z l < sint.Z loops) := by first | assumption | omega
  (try simp only [hx, _root_.decide_false, _root_.decide_true, ↓reduceIte])
  (try wp_auto)
  wp_apply (sync.join.WaitGroup.wp_Wait_of wp_Wait _ m wg_ptr) $$ [$Hwg] as -
  (try wp_auto)
  iunfold isLeasingCount at Hcnt
  icases Hcnt with ⟨%γm, #Hmu⟩
  wp_apply wp_Lock γm _ (leasingCountInv «$r0_ptr») $$ [$Hsync $Hmu] as ⟨Hmown, Hcinv⟩
  iunfold leasingCountInv at Hcinv
  icases Hcinv with ⟨%c, %h, Hck, Hht⟩
  (try wp_auto)
  wp_apply wp_Unlock γm _ (leasingCountInv «$r0_ptr») $$ [Hmown Hck Hht]
  · iframe Hmu Hmown
    inext
    iapply leasingCountInv_close «$r0_ptr» c h
    iframe Hck Hht
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    leasingEnd
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    wp_apply wp_Close as %ce' -
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  wp_apply wp_Itoa as %s1 -
  (try wp_auto)
  wp_apply wp_Itoa as %s2 -
  (try wp_auto)
  wp_apply wp_Close as %ce -
  · iframe #
  (try wp_auto)
  wp_apply wp_Close as %ce' -
  · iframe #
  (try wp_auto)
  iapply HΦ; iframe Hlt

end

end etcd_dist_client
end EtcdGrove
end Perennial
