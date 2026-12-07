/-
Lean-first (no Rocq counterpart).

The proof of `cache.renew.spec` (`Spec/.../leasetiming/cache__renew.lean`; `notes/lease-timing-scw-proof.md`,
"Phase 8"), over `cache.entryOf`, `ctx`, `guaranteed`, the clock read (`time.Now.atomicSpec`), `Time.Before`/`After`
and `keepAliveOnce.law`. Three named helpers are **`sorry`**:
- `renew_pairDrift`: the drift bound between two readings of one boot, waiting on S2's Perennial change (pairwise drift);
- `renew_nowMono`: a clock read carries a positive monotonic reading, and `startNano ≥ 0`. This is S3's window
  clause, reaching the read's update once S2 is revised;
- `renew_addKeep`: `guaranteed`'s deadline keeps `t0`'s monotonic reading. Go's `Time.Add` keeps it unless
  `t0.ext + ttl·777777000` overflows int64. Stage B's `Time.Add.monoSpec` gives only the converse, and no fact
  bounds the monotonic clock.
Everything else is proved: the dispatch of `(*Client).KeepAliveOnce` to the lessor, the entry's resources, the
clock reads' updates, the deadline arithmetic (`renew_deadlineOk`, `renew_notBefore`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__renew
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__entryOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed
public import Spec.time.NowAtomic
public import Perennial.Spec.time.Time__Before
public import Perennial.Spec.time.Time__After
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client Clock
open etcd_dist etcd_dist.view
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

/-! ### The deadline arithmetic (pure) -/

section pure
variable [GooseExts]

/-- A sum of `int64`s with a non-negative right side is at most the mathematical one. -/
theorem renew_sint_add_le (x y : w64) (hy : 0 ≤ sint.Z y) : sint.Z (x + y) ≤ sint.Z x + sint.Z y := by
  have hx := sint_bounds x
  have hyb := sint_bounds y
  have hz := sint_bounds (x + y)
  have e : sint.Z (x + y) = (sint.Z x + sint.Z y).bmod (2 ^ 64) := by
    unfold sint.Z; exact BitVec.toInt_add x y
  rw [e] at hz ⊢
  rw [Int.bmod_def] at hz ⊢
  split <;> omega

/-- **The renewed deadline is covered by the new promise** (`deadlineOk`): the deadline `t0 + ttl·777777000` from
the reading `(mono0, τ0)` of `t0`, at the promise `promiseUntil τ0 t` of a TTL `t > 0` answered to a request sent after
`τ0`. The margin, 22.2223%, is at least `2ρ/(1+ρ)` ≈ 18.2%. -/
theorem renew_deadlineOk (n0 : Nat) (mono0 s : w64) (τ0 : Rat) (t0 d : time.Time) (t dur : w64)
    (hm : 0 < sint.Z mono0) (hs : 0 ≤ sint.Z s) (ht0 : t0.ext' = mono0 - s) (hdm : d.hasMono = true)
    (hd : d.ext' = t0.ext' + dur) (hdur : sint.Z dur = sint.Z t * 777777000) (ht : 0 < sint.Z t) :
    deadlineOk ⟨n0, mono0, τ0, s⟩ d (promiseUntil τ0 t) := by
  refine ⟨hdm, ?_⟩
  simp only
  have h1 : sint.Z t0.ext' = sint.Z mono0 - sint.Z s := by rw [ht0]; exact sint_sub_pos hm hs
  have h2 := renew_sint_add_le t0.ext' dur (by omega)
  rw [← hd] at h2
  have hq : sint.Z d.ext' + sint.Z s - sint.Z mono0 ≤ sint.Z t * 777777000 := by omega
  unfold promiseUntil rho
  clear h1 h2 hdur hd ht0 hdm hm hs
  generalize sint.Z d.ext' + sint.Z s - sint.Z mono0 = A at hq ⊢
  generalize sint.Z t = T at hq ht ⊢
  have hq' : (A : Rat) ≤ (T : Rat) * 777777000 := by
    have := Rat.intCast_le_intCast.2 hq
    rw [Rat.intCast_mul] at this
    exact this
  have htq : (0 : Rat) < (T : Rat) := Rat.intCast_lt_intCast.2 ht
  clear hq ht
  generalize (A : Rat) = a at hq' ⊢
  generalize (T : Rat) = b at hq' htq ⊢
  grind

/-- **At or past the deadline**: a reading `(mono', τ')` with `τ'` past the promise `X` the deadline is covered by from
the anchor `a`, the pairwise drift between them, and `mono' ≥ a.mono`, has `Time.ext = mono' − s` not below the
deadline's. -/
theorem renew_notBefore (a : ClockAnchor) (dl now : time.Time) (X τ' : Rat) (mono' : w64)
    (hdl : deadlineOk a dl X) (hX : X ≤ τ') (hpair : clockPairOk (a.mono, a.τ) (mono', τ'))
    (hv : sint.Z a.mono ≤ sint.Z mono') (hm : 0 < sint.Z mono') (hs : 0 ≤ sint.Z a.s)
    (hnm : now.hasMono = true) (hne : now.ext' = mono' - a.s) :
    time.Time.before now dl = false := by
  obtain ⟨hdm, hdX⟩ := hdl
  have he : sint.Z now.ext' = sint.Z mono' - sint.Z a.s := by rw [hne]; exact sint_sub_pos hm hs
  have key : sint.Z dl.ext' + sint.Z a.s - sint.Z a.mono ≤ sint.Z mono' - sint.Z a.mono := by
    have hle : ((sint.Z dl.ext' + sint.Z a.s - sint.Z a.mono : Int) : Rat) ≤ (1 - rho) * (τ' - a.τ) := by
      unfold rho at hdX ⊢
      grind
    rcases Rat.le_total (a := a.τ) (b := τ') with hτ | hτ
    · have hd := driftOk_of_pair (x := (a.mono, a.τ)) (y := (mono', τ')) hτ hpair
      unfold driftOk at hd
      obtain ⟨hd1, -⟩ := hd
      have : ((sint.Z dl.ext' + sint.Z a.s - sint.Z a.mono : Int) : Rat) ≤
          ((sint.Z mono' - sint.Z a.mono : Int) : Rat) := Rat.le_trans hle hd1
      exact_mod_cast this
    · have hneg : (1 - rho) * (τ' - a.τ) ≤ 0 := by unfold rho; grind
      have : ((sint.Z dl.ext' + sint.Z a.s - sint.Z a.mono : Int) : Rat) ≤ 0 := Rat.le_trans hle hneg
      have : sint.Z dl.ext' + sint.Z a.s - sint.Z a.mono ≤ 0 := by exact_mod_cast this
      omega
  unfold time.Time.before
  simp only [hnm, hdm, Bool.and_self, ↓reduceIte, decide_eq_false_iff_not]
  omega

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [time_sem : time.Assumptions]

/-- **The pairwise drift** between two readings of one boot (S3's `DriftOk`, `Clock.readingDrift.law`'s statement).
**`sorry`: waits on S2's Perennial change (pairwise drift).** -/
theorem renew_pairDrift (i j : Nat) (x y : w64 × Rat) :
    machineReadingAt (L := hG.goose_localGS) i x ∗ machineReadingAt (L := hG.goose_localGS) j y ⊢
      ⌜clockPairOk x y⌝ := by
  sorry -- waits on S2's Perennial change (pairwise drift)

/-- `time.Now.atomicSpec` with S3's reading clause: the result carries a monotonic reading, positive, and `time`'s
`startNano` is not negative (it is `runtimeNano() − 1` of the package initializer's positive reading). -/
abbrev renewNow.spec : Prop :=
  ∀ (r : w64) (Q : Rat → Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb r ∗ Clock.readAU r Q }}
    (App (Val (@! time.Now)) (Val #()))
  {{ (t : time.Time), RET #t;
      ∃ (mono s : w64) (τ' : Rat) (n : Nat), Q τ' n mono ∗ machineClockLb mono ∗
        ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
        ⌜t.hasMono = true ∧ t.ext' = mono - s ∧ 0 < sint.Z mono ∧ 0 ≤ sint.Z s⌝ }}

/-- **A clock read carries a positive monotonic reading.** **`sorry`: monotonic reading: S3's window clause, via the
read's update (pending S2 revision).** -/
theorem renew_nowMono (wp_Now : time.Now.atomicSpec (GF := GF) (hG := hG)) : renewNow.spec (GF := GF) (hG := hG) := by
  sorry -- monotonic reading: S3's window clause, via the read's update (pending S2 revision)

/-- `guaranteed.spec` with the deadline keeping `t0`'s monotonic reading when `ok`. -/
abbrev renewGuaranteed.spec : Prop :=
  ∀ (t0 : time.Time) (ttl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed)) (Val #t0))
      (Val #ttl))
  {{ (d : time.Time) (ok : Bool), RET (PairV #d #ok);
      ⌜(ok = true ↔ 0 < sint.Z ttl ∧ sint.Z ttl ≤ 9000000000) ∧
        (ok = true → t0.hasMono = true → d.hasMono = true ∧
          ∃ dur : w64, d.ext' = t0.ext' + dur ∧ sint.Z dur = sint.Z ttl * 777777000)⌝ }}

/-- **`guaranteed`'s deadline keeps `t0`'s monotonic reading.** **`sorry`: monotonic reading: `Time.Add` keeps it
unless `t0.ext + ttl·777777000` overflows int64; `Time.Add.monoSpec` gives only the converse, and no fact bounds the
monotonic clock.** -/
theorem renew_addKeep (wp_g : guaranteed.spec (GF := GF) (hG := hG)) :
    renewGuaranteed.spec (GF := GF) (hG := hG) := by
  sorry -- monotonic reading: Time.Add keeps t0's (no int64 overflow of t0.ext + ttl·777777000; not given by any spec)

/-- `(*Time).After`: the value method on `*l` (`ptr_After_unfold`, the method set of `*Time`). -/
theorem renew_wp_ptr_After (wp_After : time.Time.After.spec (GF := GF) (hG := hG))
    (l : Loc) (t u : time.Time) :
    {{ (l ↦ t : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.Time.ty @!! go!"After")) (Val #u))
    {{ RET #(time.Time.after t u); l ↦ t }} := by
  wp_start as Hl
  wp_auto
  wp_apply wp_After
  iapply HΦ $$ Hl

/-- The first read's update: real time reached, and the reading noted. -/
theorem renew_readLb (r : w64) :
    ⊢ Clock.readAU (GF := GF) r (fun τ' n mono => iprop(realTimeLb τ' ∗ machineReadingAt n (mono, τ'))) := by
  iunfold Clock.readAU
  iintro %mono %τ' %n %Hr #Hn Hprev Ho
  ihave #Hl := ownRealTime_lb τ' $$ Ho
  imodintro
  dsimp only
  iframe Ho Hl Hn

/-- The second read's update: it happens at or after `X`, and the reading is noted. -/
theorem renew_readPast (r : w64) (X : Rat) :
    realTimeLb X ⊢ Clock.readAU (GF := GF) r (fun τ' n mono => iprop(⌜X ≤ τ'⌝ ∗ machineReadingAt n (mono, τ'))) := by
  iintro #HX
  iunfold Clock.readAU
  iintro %mono %τ' %n %Hr #Hn Hprev Ho
  icases persistent_entails_left (realTimeLb_valid (G := hG.goose_globalGS) τ' X) $$ [$Ho $HX] with ⟨⟨Ho, -⟩, %h⟩
  imodintro
  dsimp only
  iframe Ho Hn
  ipureintro
  exact h

set_option maxHeartbeats 1600000 in
theorem cache.renew.wp_proof
    (wp_entryOf : cache.entryOf.spec (GF := GF) (hG := hG))
    (wp_ctx : ctx.spec (GF := GF) (hG := hG))
    (wp_guaranteed : guaranteed.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.atomicSpec (GF := GF) (hG := hG))
    (wp_Before : time.Time.Before.spec (GF := GF) (hG := hG))
    (wp_After : time.Time.After.spec (GF := GF) (hG := hG))
    (hKA : keepAliveOnce.law (GF := GF) (hG := hG)) :
    cache.renew.spec (GF := GF) (hG := hG) := by
  intro π c Γ x hAs hlm hauth hinj
  wp_start as ⟨Hlt, Hc⟩
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iunfold cacheRes at Hc
  icases Hc with ⟨%cli, %mref, %ents, %lp, %eps, %V, #Hcli, #Hents, Hm, Hes, #Hlc⟩
  wp_auto
  wp_apply wp_entryOf $$ [$Hm] as %e Hr
  · iframe #
  icases Hr with (⟨%Hk, Hm⟩ | ⟨%Hk, Hm, He⟩)
  rotate_left
  · -- a new entry: not owned
    wp_auto
    iapply HΦ
    iframe Hlt
    iunfold cacheRes
    iexists cli, mref, (<[x.Key' := e]> ents), lp, eps, V
    iframe Hcli Hents Hm Hlc
    iapply (BigSepM.bigSepM_insert Hk).2
    iframe Hes
    iunfold entryRes
    iexists _
    iframe He
    simp
    itrivial
  icases (BigSepM.bigSepM_lookup_acc Hk).1 $$ Hes with ⟨He, Hclose⟩
  iunfold entryRes at He
  icases He with ⟨%v, He, Hown⟩
  wp_auto
  cases hown : v.owned'
  · -- not owned
    wp_auto
    iapply HΦ
    iframe Hlt
    iunfold cacheRes
    iexists cli, mref, ents, lp, eps, V
    iframe Hcli Hents Hm Hlc
    iapply Hclose
    iunfold entryRes
    iexists v
    rw [hown]
    iframe He Hown
  simp only [↓reduceIte]
  iunfold ownedRes at Hown
  icases Hown with ⟨%g, Htok, %X, %a, #Hv, #Ha, %Hdl⟩
  ihave #Ha' := Ha
  iunfold cacheAnchor at Ha'
  icases Ha' with ⟨#Han, #Hamono, #Has⟩
  wp_apply (renew_nowMono wp_Now a.mono
      (fun τ' n mono => iprop(realTimeLb τ' ∗ machineReadingAt n (mono, τ')))) $$ []
    as %t0 ⟨%mono0, %s0, %τ0, %n0, ⟨#Hl0, #Hn0⟩, #Hlb0, %Hr0, #Hs0, %Ht0⟩
  · iframe #
    iapply renew_readLb
  wp_apply (wp_ctx hAs) as %kctx %kcd %kcancel ⟨#Hcancel, #Hctx, #Hce⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, #Hlf, -⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply (hKA cli lp eps V Γ (fun _ => True) kctx kcd v.lease' g τ0 hlm hauth hinj) $$ [$Hlt $Htok]
    as %r %err ⟨Hlt, Htok, Hres⟩
  · iframe #
  wp_apply Hcancel
  icases Hres with (⟨%Hrn, %t, #Httl, Hres⟩ | %Hres)
  · simp only [Hrn, decide_false, Bool.not_false]
    wp_auto
    icases Hres with (⟨%Hok, #Hnew⟩ | ⟨%Hnf, Hend⟩)
    · obtain ⟨Herr, Htpos⟩ := Hok
      subst Herr
      have e0 : sint.Z (W64 0) = 0 := by decide
      rw [decide_eq_false (by omega)]
      wp_auto
      wp_apply (renew_addKeep wp_guaranteed t0 t) as %d %ok %Hg
      cases ok
      · -- out of range: ownership dropped
        wp_auto
        iapply HΦ
        iframe Hlt
        iunfold cacheRes
        iexists cli, mref, ents, lp, eps, V
        iframe Hcli Hents Hm Hlc
        iapply Hclose
        iunfold entryRes
        iexists _
        iframe He
        simp
        itrivial
      wp_auto
      wp_apply (renew_wp_ptr_After wp_After) $$ [$d] as d
      cases hA : d.after v.deadline'
      · -- the old deadline is later: kept
        wp_auto
        iapply HΦ
        iframe Hlt
        iunfold cacheRes
        iexists cli, mref, ents, lp, eps, V
        iframe Hcli Hents Hm Hlc
        iapply Hclose
        iunfold entryRes
        iexists v
        iframe He
        simp only [hown, ↓reduceIte]
        iunfold ownedRes
        iexists g
        iframe Htok
        iexists X, a
        iframe Hv Ha
        ipureintro
        exact Hdl
      · -- the new deadline, from `t0`'s reading, under the new promise
        wp_auto
        obtain ⟨hdm, dur, hd, hdur⟩ := Hg.2 rfl Ht0.1
        iapply HΦ
        iframe Hlt
        iunfold cacheRes
        iexists cli, mref, ents, lp, eps, V
        iframe Hcli Hents Hm Hlc
        iapply Hclose
        iunfold entryRes
        iexists _
        iframe He
        simp only [hown, ↓reduceIte]
        iunfold ownedRes
        iexists g
        iframe Htok
        iexists (promiseUntil τ0 t), ⟨n0, mono0, τ0, s0⟩
        iframe Hnew
        isplitl []
        · iunfold cacheAnchor
          iframe Hn0 Hlb0 Hs0
        ipureintro
        exact renew_deadlineOk n0 mono0 s0 τ0 t0 d t dur Ht0.2.2.1 Ht0.2.2.2 Ht0.2.1 hdm hd hdur Htpos
    · -- the grant ended: every promise of it has passed, the deadline among them
      obtain ⟨-, Htneg⟩ := Hnf
      have e0 : sint.Z (W64 0) = 0 := by decide
      rw [decide_eq_true (by omega)]
      iunfold grantEnded at Hend
      ihave #Hpast := Hend $$ Htok
      ihave #HX := Hpast $$ Hv
      wp_auto
      wp_apply (renew_nowMono wp_Now a.mono
          (fun τ' n mono => iprop(⌜X ≤ τ'⌝ ∗ machineReadingAt n (mono, τ')))) $$ []
        as %now ⟨%mono1, %s1, %τ1, %n1, ⟨%HXτ, #Hn1⟩, #Hlb1, %Hr1, #Hs1, %Hnow⟩
      · iframe #
        iapply renew_readPast $$ HX
      icombine Has Hs1 gives %Hss
      subst Hss
      ihave %Hpair := renew_pairDrift a.n n1 (a.mono, a.τ) (mono1, τ1) $$ [$Han $Hn1]
      wp_apply wp_Before
      rw [renew_notBefore a v.deadline' now X τ1 mono1 Hdl HXτ Hpair Hr1 Hnow.2.2.1 Hnow.2.2.2
        Hnow.1 Hnow.2.1]
      wp_auto
      iapply HΦ
      iframe Hlt
      iunfold cacheRes
      iexists cli, mref, ents, lp, eps, V
      iframe Hcli Hents Hm Hlc
      iapply Hclose
      iunfold entryRes
      iexists _
      iframe He
      simp
      itrivial
  · obtain ⟨Herr, Hr⟩ := Hres
    subst Hr
    wp_auto
    cases err with
    | nil => exact absurd rfl Herr
    | ok i =>
      wp_auto
      iapply HΦ
      iframe Hlt
      iunfold cacheRes
      iexists cli, mref, ents, lp, eps, V
      iframe Hcli Hents Hm Hlc
      iapply Hclose
      iunfold entryRes
      iexists _
      iframe He
      simp
      itrivial

end proof

end leasetiming
end EtcdGrove
end Perennial
