/- Lean-first (no Rocq counterpart).

`Serve(s, in)` on an API server of the dist deployment (k8s-dist K8-18a): `Apply`'s proof
(`etcd3/Apply.lean`) without the cache and over the shared cluster (`Serve.spec`'s header). Its
callees are taken as specs: `callD.spec` (the store's calls with the dist update families,
`k8s_dist.callPreD`) and `runWatchD.spec` (a watcher's input, K8-6).

- The continuation `Φt v := ∀ y, ⌜v = #(boxOut y)⌝ -∗ threadTok -∗ Φ #y`: `Serve` returns the unboxed
  output, lintest's update (`linUD`) sees it boxed (`go.intoVal_inj` gives `o' = boxOut y`).
- The members of the store's client are the one cluster's KV (`pfxHs_of_eq`), so each arm's update
  family comes from the shared KV's share and invariant, as `Apply`'s from `kInv`:
  - Create: `createD_k8sAu1D`; `EOther`: `writeD_err_commit`, then `pendD_k8sAu1D`;
  - Delete/GuaranteedUpdate: `rwCallD`, `rwD_k8sAuRWD`; `EOther`: `pendD_k8sAuRWD`;
  - Get: `getCallD`, `getD_maker`, after the call `getCallD_take` (below); `EOther`:
    `readD_err_commit`, `plainLD_maker`;
  - List: `listCallD`, `listD_maker`/`listD_makerP`, then `listD_commit_proph`; `EOther`:
    `readD_err_commit`, `plainLD_maker`/`plainLD_makerP`;
  - Watch: `runWatchD.spec` with `linUD`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.callD
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.runWatchD
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Proph
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.OutRevsModel
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 16384

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s
open github_com.anishathalye.porcupine go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- An output of the plain value `z` is `z` with some `Raw` (`Apply.lean`'s). -/
private theorem setRaw_of_plain' {y z : Output} (h : plainOut y = z) : ∃ r, y = { z with Raw' := r } :=
  ⟨y.Raw', by rw [← h]⟩

/-- `OutRevsBelow` reads no `Raw'`: it holds of an output when it holds of one with the same plain value. -/
private theorem outRevsBelow_plain' {B : Nat} {x : Input} {y z : Output} (h : plainOut y = plainOut z)
    (hz : OutRevsBelow B x z) : OutRevsBelow B x y := by
  have hz' : OutRevsBelow B x (plainOut z) := hz
  rw [← h] at hz'
  exact hz'

/-- `WFailed'` is a plain field: an output has the one of its plain value. -/
private theorem wfailed_plain' {y z : Output} (h : plainOut y = z) (hz : z.WFailed' = false) :
    y.WFailed' = false := by
  have h' := congrArg Output.WFailed' h
  simp only [plainOut] at h'
  rw [h']; exact hz

/-- The driver's output of a store answer is never a failed watch's. -/
private theorem outOf_wfailed' {E : Type} (r : KResp DObj E) : (outOf r).WFailed' = false := by
  unfold outOf; split <;> rfl

/-- The model's unary output is never a failed watch's. -/
private theorem kStep_wfailed' (eD eU : GoInterface) (x : Input) (ks : KSt DObj) :
    (kStep eD eU x ks).2.WFailed' = false := by
  unfold kStep; repeat' split
  all_goals exact outOf_wfailed' _

/-- A list's answer is never a failed watch's. -/
private theorem lOut_wfailed' (x : Input) (σ : KVState) : (lOut x σ).WFailed' = false := by
  unfold lOut; split
  · simp only [listOutDriver]
    repeat' split
    all_goals rfl
  all_goals rfl

/-- The continuation at an output is the continuation at any output of its plain value (`Apply.lean`'s). -/
private theorem contAt_plain' (g0 : HSt) (x : Input) (y z : Output) (Φ : val → IProp GF)
    (h : plainOut y = plainOut z) : contAt g0 x z Φ ⊢ contAt g0 x y Φ := by
  iintro HΦ %y' %hy' Hio
  ihave H := HΦ $$ %y' %(hy'.trans h) Hio
  iexact H

/-- `ansOk` reads the plain fields only. -/
private theorem ansOk_plain' (c : StoreCfg GF DObj) (y : Output) : ansOk c y = ansOk c (plainOut y) := rfl

include hG sem package_sem in
/-- The boxed input determines the input. -/
private theorem boxIn_inj' {x x' : Input} (h : boxIn x = boxIn x') : x = x' :=
  Input_intoVal_inj (sem := sem) (package_sem := package_sem)
    (GoInterfaceOk.mk.inj (GoInterface.ok.inj h)).2

/-- **`Serve` takes a `Get`'s continuation** after the reply (`getCall_take` over `getCallD`): the
commit bit holds `σ`, so the call invariant is on its committed side, its continuation still there
(`Serve` holds the token). -/
theorem getCallD_take (γ : KNames) (c : StoreCfg GF DObj) (g0 : HSt) (eD eU : GoInterface)
    (γc γt γp : GName) (x : Input) (Φ : val → IProp GF) (σ : KVState) :
    k8s_dist.getCallD γ c g0 eD eU γc γt γp x Φ ∗ dghostVar γc DFrac.discard (some σ) ∗
      dghostVar γt (DFrac.own 1) () ∗ £ 1 ⊢
      |={⊤}=> (contAt g0 x (kStep eD eU x (c.abs σ)).2 Φ ∗ ansOk c (kStep eD eU x (c.abs σ)).2 ∗
        ⌜OutRevsBelow (2 ^ 61) x (kStep eD eU x (c.abs σ)).2⌝) := by
  iintro ⟨#Hc, #Hv, Htok, Hlc⟩
  unfold k8s_dist.getCallD
  iinv Hc with Hci Hclosec
  icases Hci with (⟨-, -, >Hγc⟩ | ⟨%σ', %R', >#Hv', >#Hp', >%Hrev', >#HL, Hrest⟩)
  · ihave %Hbad := dghostVar_valid_2 γc _ _ _ _ $$ Hv Hγc
    exfalso
    cases Hbad.2
  · ihave %Hvv := dghostVar_agree γc _ _ _ _ $$ Hv Hv'
    simp only [Option.some.injEq] at Hvv
    subst Hvv
    imod lc_fupd_elim_later $$ Hlc Hrest with Hrest
    icases Hrest with (HΦ | Htok')
    · imod Hclosec $$ [Htok] with -
      · inext
        iright
        iexists σ, R'
        iframe Hv Hp' HL
        isplitr
        · ipureintro; exact Hrev'
        iright
        iexact Htok
      imodintro
      iexact HΦ
    · iexfalso
      iapply tok_excl γt
      iframe Htok Htok'

set_option hygiene false in
/-- `Serve`'s three `ResolveU64`s, the first with the output's error kind (`Hxs`). -/
local macro "resolve3" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
    p_ptr _ p xs _) $$ [p Hp] as %xs1 ⟨%Hxs, p, Hp⟩
  · iframe
  (try wp_auto)
  wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
    p_ptr _ p xs1 _) $$ [p Hp] as %xs2 ⟨-, p, Hp⟩
  · iframe
  (try wp_auto)
  wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
    p_ptr _ p xs2 _) $$ [p Hp] as %xs3 ⟨-, p, Hp⟩
  · iframe
  (try wp_auto)))

set_option hygiene false in
/-- `resolve3`'s first (for a ghost update after it). -/
local macro "resolve1" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
    p_ptr _ p xs _) $$ [p Hp] as %xs1 ⟨%Hxs, p, Hp⟩
  · iframe))

set_option hygiene false in
/-- `resolve3`'s last two. -/
local macro "resolve2" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
    p_ptr _ p xs1 _) $$ [p Hp] as %xs2 ⟨-, p, Hp⟩
  · iframe
  (try wp_auto)
  wp_apply (linkv.wp_ptr_ResolveU64_typed github_com.goose_lang.primitive.ProphId.wp_ResolveU64
    p_ptr _ p xs2 _) $$ [p Hp] as %xs3 ⟨-, p, Hp⟩
  · iframe
  (try wp_auto)))

theorem Serve.wp_proof (wp_callD : callD.spec (GF := GF) (hG := hG))
    (wp_runWatchD : runWatchD.spec (GF := GF) (hG := hG)) :
    Serve.spec (GF := GF) (hG := hG) := by
  intro _ _ γ sp c g0 γk γs γsh okS σ₀ l0 hc hpfx hrp hdi hvi hAs hse htb hnr hokS hmem hg
  iintro #Hpkg #Hpe #Hst #Hpfx #Hinv #Hl0 #Hrs #Hsw #Hwl
  have hcd : CfgD c := ⟨by rw [hc]; rfl, by simp only [StoreCfg.pfx, hpfx, hrp]; rfl⟩
  ihave #Hpfxs := k8s_dist.pfxHs_of_eq γk c.K.kvs γs γsh okS σ₀ hmem $$ Hpfx
  ihave #Hi : (github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.drvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave ⟨%lD, %lU, #HD, #HU, -, -⟩ := drvInit_sents $$ Hi
  iintro %x
  imodintro
  iintro %Φ ⟨Hin, Htt⟩ HAU
  iunfold kInOk at Hin
  icases Hin with ⟨%x', %Hin, #Hca⟩
  obtain ⟨hxx, HgenA, hfl⟩ := Hin
  obtain rfl := boxIn_inj' (GF := GF) (hG := hG) hxx
  -- the continuation, with the goroutine's token curried and the output unboxed
  obtain ⟨Φt, hΦt⟩ : ∃ Φt : val → IProp GF,
      Φt = fun v => iprop(∀ y : Output, ⌜v = #(boxOut y)⌝ -∗ threadTok -∗
        ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ -∗
        ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ -∗ ⌜OutRevsBelow (2 ^ 61) x y⌝ -∗
        (∃ b, rawCompOk x y.Raw' b) -∗ (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) -∗ Φ #y) :=
    ⟨_, rfl⟩
  wp_func_call
  wp_call
  wp_auto_lc 2
  ihave HU : k8s_dist.linUD γ g0 (boxIn x) Φt $$ [HAU]
  · subst hΦt
    iunfold k8s_dist.linUD
    imod HAU with ⟨%S, HS, Hcl⟩
    imodintro
    iexists S
    iframe HS
    iintro %S' %o Hst
    imod Hcl $$ [Hst] with Hk
    · iexact Hst
    imodintro
    iintro %o' %heq Hio %y %hv Htt %Hcap %Hwf %Hrb Hrc Hco
    obtain rfl : o' = boxOut y := go.intoVal_inj hv
    iapply Hk
    iframe
    try (ipureintro; exact ⟨heq, Hcap, Hwf, Hrb⟩)
    try (ipureintro; exact ⟨Hcap, Hwf, Hrb⟩)
    try (ipureintro; exact ⟨Hwf, Hrb⟩)
    try (ipureintro; exact Hwf)
    try (ipureintro; exact ⟨heq, Hcap, Hrb⟩)
    try (ipureintro; exact ⟨Hcap, Hrb⟩)
    try (ipureintro; exact ⟨heq, Hcap⟩)
    try (ipureintro; exact heq)
    try (ipureintro; exact Hcap)
    try (ipureintro; exact Hrb)
  wp_if_destruct
  · -- a watcher's watch: `runWatch` on the shared KV (`runWatchD.spec`)
    wp_apply (wp_runWatchD γ sp c g0 γk γs γsh okS σ₀ l0 x Φt hc hpfx hrp hdi hvi htb hnr hmem hg
      Hif HgenA hfl) $$ [Htt HU] as %y %o %ok ⟨HΦ, %Hcap, %Hrb, Htt, %Hre, #Hcmp⟩
    · iframe #
      iframe
    subst hΦt
    ihave #Hrc := rawCompOk_watch x y.Raw' Hif Hre $$ Hcmp
    iapply HΦ $$ %y %rfl Htt %(fun _ => Hcap) %(fun h => absurd Hif h) %Hrb Hrc
    iintro %h
    exact absurd Hif h.1
  -- a unary client's operation
  have hk5 : ¬ x.Kind' = W64 5 := Hif
  have Hgen : GenIn x := HgenA.resolve_right (fun h => hk5 h.1)
  have hfin : ∀ y : Output, contAt g0 x y Φt ∗ threadTok ∗
      (∃ b, rawCompOk x y.Raw' b) ∗
      (⌜plainOut y = otherL⌝ ∨
        (k8s_correctness.rawOk x y ∗ ansOk c y ∗ ⌜OutRevsBelow (2 ^ 61) x y ∧ y.WFailed' = false⌝)) ⊢
      Φ #y := by
    intro y
    subst hΦt
    iintro ⟨HΦc, Htt, #Hrc, #Hr⟩
    ihave %hrb : ⌜OutRevsBelow (2 ^ 61) x y⌝ $$ [Hr]
    · icases Hr with (%h | ⟨-, -, %h⟩)
      · ipureintro; exact outRevsBelow_plain' (by rw [h]; rfl) (outRevsBelow_otherL _ x (by decide))
      · ipureintro; exact h.1
    ihave %hwf : ⌜y.WFailed' = false⌝ $$ [Hr]
    · icases Hr with (%h | ⟨-, -, %h⟩)
      · ipureintro; exact wfailed_plain' h rfl
      · ipureintro; exact h.2
    ihave #Hans : ansOk c y $$ [Hr]
    · icases Hr with (%h | ⟨-, #h, -⟩)
      · have hO : otherL.Err' ≠ W64 0 := by simp [otherL, errOutL]
        rw [ansOk_plain' c y, h]
        unfold ansOk
        rw [if_neg (fun h' => hO h'.1)]
        itrivial
      · iexact h
    ihave #Hr : (⌜plainOut y = otherL⌝ ∨ k8s_correctness.rawOk x y : IProp GF) $$ [Hr]
    · icases Hr with (%h | ⟨#h, -⟩)
      · ileft; ipureintro; exact h
      · iright; iexact h
    ihave HΦc := HΦc $$ %y %rfl [Hr]
    · simp only [k8setcd3S]
      ihave Hw : (⌜x.Kind' ≠ W64 5⌝ ∨ k8s_correctness.wrawOk g0.st.rv x y : IProp GF) $$ []
      · ileft; ipureintro; exact hk5
      ihave Hr : (⌜x.Kind' = W64 5 ∨ plainOut y = otherL⌝ ∨ k8s_correctness.rawOk x y : IProp GF) $$ [Hr]
      · icases Hr with (%h | #h)
        · ileft; ipureintro; exact Or.inr h
        · iright; iexact h
      iexists x, y
      iframe Hr Hw
      ipureintro
      exact ⟨rfl, rfl, fun h => absurd h hk5, HgenA, hfl⟩
    iapply HΦc $$ %y %rfl Htt %(fun h => absurd h hk5) %(fun _ => hwf) %hrb Hrc
    iintro %h
    iunfold ansOk at Hans
    isimp only [if_pos (show y.Err' = W64 0 ∧ y.Name' ≠ [] from h.2), cachedOf] at Hans
    iexact Hans
  obtain ⟨hx, hkey, hpp⟩ := genIn_ok x Hgen
  have hkey' : prepareKeyM c.resourcePrefix (storeKeyL x.Key') false = some (storeKeyL x.Key') := by
    rw [hrp]; exact hkey
  have hpp' : c.pathPrefix ++ storeKeyL x.Key' = mkeyL x.Key' := by rw [hpfx]; exact hpp
  wp_apply +noauto (linkv.wp_NewProph_typed (τ := w64) github_com.goose_lang.primitive.wp_NewProph)
    as %p %xs Hp
  -- a write's time receipt (R-a), from `call`'s resolution: paid to the share's update
  wp_take_receipt as Hr1
  have hQp : ∀ (R m : w64) (σ : KVState),
      (fun (_ _ : w64) => k8s_dist.plainLD (GF := GF) c γ) R m σ ⊢ (⌜kvWf c σ⌝ : IProp GF) :=
    fun _ _ σ => (k8s_dist.plainLD_pure c γ σ).trans (by iintro %h; ipureintro; exact h.1)
  have hQL0 : ∀ (R : w64) (σ : KVState), (fun (_ : w64) => k8s_dist.plainLD (GF := GF) c γ) R σ ⊢
      ⌜kvWf c σ ∧ kvWfHist c σ ∧ kvKeysShortP regP σ ∧ valsOkP σ⌝ := fun _ σ =>
    (k8s_dist.plainLD_pure c γ σ).trans (by
      iintro %h; ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
  have hQLP0 : ∀ (R : w64) (σ σ' : KVState), (fun (_ : w64) => k8s_dist.plainLD (GF := GF) c γ) R σ ∗
      listP σ σ' ⊢ ⌜kvSameHist σ σ' ∧ σ.rev ≤ σ'.rev⌝ := fun _ σ σ' => k8s_dist.plainLDP_pure c γ σ σ'
  have hQLr0 : ∀ (R : w64) (σ : KVState), (fun (_ : w64) => k8s_dist.plainLD (GF := GF) c γ) R σ ⊢
      ⌜σ.rev < 2 ^ 63⌝ := fun _ σ =>
    (k8s_dist.plainLD_pure c γ σ).trans (by iintro %h; ipureintro; omega)
  by_cases Hok : xs.head? = some (W64 4)
  · -- the prophecy says `EOther`: commit now
    rcases Hgen.2.1 with h0 | h1 | h2 | h3 | h4
    · -- a `Create`: committed now, pending; the store's firing is its late effect
      have hw : isWriteL x = true := by simp only [isWriteL, h0]; decide
      have h4k : ¬ x.Kind' = W64 4 := by rw [h0]; decide
      iapply fupd_wp
      imod (k8s_dist.writeD_err_commit γ c g0 γs γsh σ₀ x hx Hgen.2.2.1 hw Φt) $$ [HU]
        with ⟨%n, HΦc, Htok⟩
      · iframe Hinv HU
      imodintro
      have hau := client.bigAndL_of_sep c.K.kvs
        (iprop(pendTok γ n x ∗ ⧗ 1 ∗ k8s_dist.kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0))
        (fun sv : KVNames => etcd_dist.kvPfxHP sv regP γs okS γsh σ₀)
        (fun sv : KVNames => k8s_dist.k8sAu1D sv c okS (createStep x) (fun _ => iprop(True)))
        (fun sv _ => by
          iintro ⟨⟨Ht, Hr, #Hi, #Hl⟩, #Hp⟩
          iapply k8s_dist.pendD_k8sAu1D γ c hcd g0 sv γs γsh okS σ₀ l0 (sentV lD) (sentV lU) n x h0
          iframe Ht Hr Hi Hl Hp)
      ihave Hau := hau $$ [Htok Hr1]
      · iframe Htok Hr1 Hinv Hl0 Hpfxs
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(True) (fun _ => iprop(True))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt Hau] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_pos h0]
        iexact Hau
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, -, %Hy, -⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        have hconv : contAt (GF := GF) g0 x otherL Φt ⊢
            contAt g0 x ⟨W64 4, [], 0, [], [], [], [], [], [], [], 0, [], 0, [], false, 0, [], false, r⟩ Φt :=
          contAt_plain' g0 x _ otherL Φt rfl
        ihave HΦc := hconv $$ HΦc
        iapply (hfin _)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        ileft; ipureintro; rfl
      · rw [callOut, if_neg h4k] at Hy
        obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy
        resolve3
        rw [Hxs] at Hok
        simp only [List.head?_cons, Option.some.injEq] at Hok
        exact absurd Hok (kStep_err _ _ _ _ (Or.inl h0))
    · -- a `Delete`: committed now, pending; the store's firing is its late effect
      have hw : isWriteL x = true := by simp only [isWriteL, h1]; decide
      have h4k : ¬ x.Kind' = W64 4 := by rw [h1]; decide
      iapply fupd_wp
      imod (k8s_dist.writeD_err_commit γ c g0 γs γsh σ₀ x hx Hgen.2.2.1 hw Φt) $$ [HU]
        with ⟨%n, HΦc, Htok⟩
      · iframe Hinv HU
      imodintro
      have hstep : ∀ ks, delStep (mkeyL x.Key') (preD x) (rejD (sentV lD) x.HasReject' x.Reject') ks =
          (kStep (sentV lD) (sentV lU) x ks).1 := by
        intro ks; rw [kStep, if_neg (show ¬ x.Kind' = W64 0 by rw [h1]; decide), if_pos h1]; rfl
      ihave Haus := (BigSepL.bigSepL_impl (l := c.K.kvs)
          (Φ := fun _ (sv : KVNames) => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀)
          (Ψ := fun _ (sv : KVNames) => k8s_dist.k8sAuRWD sv c okS
            (delStep (mkeyL x.Key') (preD x) (rejD (sentV lD) x.HasReject' x.Reject'))
            iprop(pendTok γ n x ∗ ⧗ 1) (fun _ => iprop(True)))) $$ Hpfxs
      ihave Haus := Haus $$ []
      · imodintro
        iintro %k %sv %_ #Hp
        iapply k8s_dist.pendD_k8sAuRWD γ c hcd g0 sv γs γsh okS σ₀ l0 (sentV lD) (sentV lU) n x _ hstep
        iframe Hp Hinv Hl0
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(pendTok γ n x ∗ ⧗ 1) (fun _ => iprop(True))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt Htok Hr1 Haus] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_neg (show ¬ x.Kind' = W64 0 by rw [h1]; decide), if_pos h1]
        iframe Htok Hr1 Haus
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, -, %Hy, -⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        have hconv : contAt (GF := GF) g0 x otherL Φt ⊢
            contAt g0 x ⟨W64 4, [], 0, [], [], [], [], [], [], [], 0, [], 0, [], false, 0, [], false, r⟩ Φt :=
          contAt_plain' g0 x _ otherL Φt rfl
        ihave HΦc := hconv $$ HΦc
        iapply (hfin _)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        ileft; ipureintro; rfl
      · rw [callOut, if_neg h4k] at Hy
        obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy
        resolve3
        rw [Hxs] at Hok
        simp only [List.head?_cons, Option.some.injEq] at Hok
        exact absurd Hok (kStep_err _ _ _ _ (Or.inr (Or.inl h1)))
    · -- a `GuaranteedUpdate`: committed now, pending; the store's firing is its late effect
      have hw : isWriteL x = true := by simp only [isWriteL, h2]; decide
      have h4k : ¬ x.Kind' = W64 4 := by rw [h2]; decide
      iapply fupd_wp
      imod (k8s_dist.writeD_err_commit γ c g0 γs γsh σ₀ x hx Hgen.2.2.1 hw Φt) $$ [HU]
        with ⟨%n, HΦc, Htok⟩
      · iframe Hinv HU
      imodintro
      have hstep : ∀ ks, updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD (sentV lU) x) ks =
          (kStep (sentV lD) (sentV lU) x ks).1 := by
        intro ks; rw [kStep, if_neg (show ¬ x.Kind' = W64 0 by rw [h2]; decide),
          if_neg (show ¬ x.Kind' = W64 1 by rw [h2]; decide), if_pos h2]; rfl
      ihave Haus := (BigSepL.bigSepL_impl (l := c.K.kvs)
          (Φ := fun _ (sv : KVNames) => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀)
          (Ψ := fun _ (sv : KVNames) => k8s_dist.k8sAuRWD sv c okS
            (updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD (sentV lU) x))
            iprop(pendTok γ n x ∗ ⧗ 1) (fun _ => iprop(True)))) $$ Hpfxs
      ihave Haus := Haus $$ []
      · imodintro
        iintro %k %sv %_ #Hp
        iapply k8s_dist.pendD_k8sAuRWD γ c hcd g0 sv γs γsh okS σ₀ l0 (sentV lD) (sentV lU) n x _ hstep
        iframe Hp Hinv Hl0
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(pendTok γ n x ∗ ⧗ 1) (fun _ => iprop(True))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt Htok Hr1 Haus] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_neg (show ¬ x.Kind' = W64 0 by rw [h2]; decide),
          if_neg (show ¬ x.Kind' = W64 1 by rw [h2]; decide), if_pos h2]
        iframe Htok Hr1 Haus
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, -, %Hy, -⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        have hconv : contAt (GF := GF) g0 x otherL Φt ⊢
            contAt g0 x ⟨W64 4, [], 0, [], [], [], [], [], [], [], 0, [], 0, [], false, 0, [], false, r⟩ Φt :=
          contAt_plain' g0 x _ otherL Φt rfl
        ihave HΦc := hconv $$ HΦc
        iapply (hfin _)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        ileft; ipureintro; rfl
      · rw [callOut, if_neg h4k] at Hy
        obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy
        resolve3
        rw [Hxs] at Hok
        simp only [List.head?_cons, Option.some.injEq] at Hok
        exact absurd Hok (kStep_err _ _ _ _ (Or.inr (Or.inr (Or.inl h2))))
    · -- a `Get`: committed now, failed
      have hk : ¬(x.Kind' = W64 0 ∨ x.Kind' = W64 1 ∨ x.Kind' = W64 2) := by
        rw [h3]; decide
      have hk0 : ¬ x.Kind' = W64 0 := fun h => hk (Or.inl h)
      have hk1 : ¬ x.Kind' = W64 1 := fun h => hk (Or.inr (Or.inl h))
      have hk2 : ¬ x.Kind' = W64 2 := fun h => hk (Or.inr (Or.inr h))
      have h4k : ¬ x.Kind' = W64 4 := by rw [h3]; decide
      have hw : isWriteL x = false := by simp only [isWriteL, h3]; decide
      iapply fupd_wp
      imod (k8s_dist.readD_err_commit γ c g0 γs γsh σ₀ x hw hk5 Φt) $$ [HU] with HΦc
      · iframe Hinv HU
      imodintro
      ihave Hmk := k8s_dist.plainLD_maker γ c hcd g0 c.K.kvs γs γsh okS σ₀ l0 $$ []
      · iframe Hpfxs Hinv Hl0
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(True) (fun _ => iprop(True))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt Hmk] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_neg hk0, if_neg hk1, if_neg hk2]
        iintro %R %m
        ispecialize Hmk $$ %R
        iexact Hmk
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, -, %Hy, -⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        have hconv : contAt (GF := GF) g0 x otherL Φt ⊢
            contAt g0 x ⟨W64 4, [], 0, [], [], [], [], [], [], [], 0, [], 0, [], false, 0, [], false, r⟩ Φt :=
          contAt_plain' g0 x _ otherL Φt rfl
        ihave HΦc := hconv $$ HΦc
        iapply (hfin _)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        ileft; ipureintro; rfl
      · rw [callOut, if_neg h4k] at Hy
        obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy
        resolve3
        rw [Hxs] at Hok
        simp only [List.head?_cons, Option.some.injEq] at Hok
        -- a `Get` never answers `EOther` (above the state's revision it answers `ETooLarge`)
        exact absurd Hok (kStep_get_ne4 _ _ x _ h3)
    · -- a list: committed now, failed
      have hw : isWriteL x = false := by simp only [isWriteL, h4]; decide
      iapply fupd_wp
      imod (k8s_dist.readD_err_commit γ c g0 γs γsh σ₀ x hw hk5 Φt) $$ [HU] with HΦc
      · iframe Hinv HU
      imodintro
      ihave HmkQ := k8s_dist.plainLD_maker γ c hcd g0 c.K.kvs γs γsh okS σ₀ l0 $$ []
      · iframe Hpfxs Hinv Hl0
      ihave #HmkP := k8s_dist.plainLD_makerP γ c hcd g0 c.K.kvs γs γsh okS σ₀ l0 $$ []
      · iframe Hpfxs Hinv Hl0
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(True) (fun _ => iprop(True))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt HmkQ] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_pos h4]
        iunfold listPre
        iframe HmkQ HmkP
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, -, %Hy, -⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        have hconv : contAt (GF := GF) g0 x otherL Φt ⊢
            contAt g0 x ⟨W64 4, [], 0, [], [], [], [], [], [], [], 0, [], 0, [], false, 0, [], false, r⟩ Φt :=
          contAt_plain' g0 x _ otherL Φt rfl
        ihave HΦc := hconv $$ HΦc
        iapply (hfin _)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        ileft; ipureintro; rfl
      · rw [callOut, if_pos h4] at Hy
        obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy
        resolve3
        rw [Hxs] at Hok
        simp only [List.head?_cons, Option.some.injEq] at Hok
        -- a list never answers `EOther`
        have h := lOut_ans x σ hx h4
        simp [ansOf, Hok] at h
  · -- the prophecy says the call answers
    rcases Hgen.2.1 with h0 | h1 | h2 | h3 | h4
    · -- a `Create`: committed at the write's firing
      have h4k : ¬ x.Kind' = W64 4 := by rw [h0]; decide
      have hau := client.bigAndL_of_sep c.K.kvs
        (iprop(k8s_dist.linUD γ g0 (boxIn x) Φt ∗ ⧗ 1 ∗ k8s_dist.kInvD γ c g0 γs γsh σ₀ ∗ monoListLbOwn γsh l0))
        (fun sv : KVNames => etcd_dist.kvPfxHP sv regP γs okS γsh σ₀)
        (fun sv : KVNames => k8s_dist.k8sAu1D sv c okS (createStep x)
          (fun σ => iprop(contAt g0 x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 Φt ∗
            ansOk c (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 ∗
            ⌜OutRevsBelow (2 ^ 61) x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2⌝)))
        (fun sv _ => by
          iintro ⟨⟨HU', Hr, #Hi, #Hl⟩, #Hp⟩
          iapply k8s_dist.createD_k8sAu1D γ c hcd g0 sv γs γsh okS σ₀ l0 (sentV lD) (sentV lU) x hx
            Hgen.2.2.1 h0 Φt
          iframe HU' Hr Hi Hl Hp)
      ihave Hau := hau $$ [HU Hr1]
      · iframe HU Hr1 Hinv Hl0 Hpfxs
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(True)
          (fun σ => iprop(contAt g0 x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 Φt ∗
            ansOk c (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 ∗
            ⌜OutRevsBelow (2 ^ 61) x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2⌝))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt Hau] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_pos h0]
        iexact Hau
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, HΦc, %Hy, #Hraw⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        exact absurd (by rw [Hxs]; rfl) Hok
      · isimp only [if_neg h4k] at HΦc
        iunfold callAt at HΦc
        isimp only [if_pos (Or.inl h0)] at HΦc
        rw [callOut, if_neg h4k] at Hy
        resolve3
        icases HΦc with ⟨HΦc, #Hans, %_Hob⟩
        ihave HΦc := contAt_plain' g0 x y _ Φt (by rw [Hy, kStep_plain]) $$ HΦc
        ihave #Hans : ansOk c y $$ [Hans]
        · rw [ansOk_plain' c y, Hy]; iexact Hans
        iapply (hfin y)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        iright; iframe Hraw Hans
        ipureintro; exact ⟨outRevsBelow_plain' (by rw [Hy, kStep_plain]) _Hob, wfailed_plain' Hy (kStep_wfailed' _ _ _ _)⟩
    · -- a `Delete`: committed where the store hands the call's token
      have h4k : ¬ x.Kind' = W64 4 := by rw [h1]; decide
      imod dghostVar_alloc (GF := GF) () with ⟨%γt, Htok⟩
      imod inv_alloc callN ⊤ iprop((k8s_dist.linUD γ g0 (boxIn x) Φt ∗ £ 1) ∨
          dghostVar γt (DFrac.own 1) ()) $$ [HU Hlc1] with #Hci
      · inext
        ileft
        iframe Hlc1 HU
      ihave #Hc : k8s_dist.rwCallD γ g0 γt x Φt $$ []
      · iunfold k8s_dist.rwCallD; iexact Hci
      have hstep : ∀ ks, delStep (mkeyL x.Key') (preD x) (rejD (sentV lD) x.HasReject' x.Reject') ks =
          (kStep (sentV lD) (sentV lU) x ks).1 := by
        intro ks; rw [kStep, if_neg (show ¬ x.Kind' = W64 0 by rw [h1]; decide), if_pos h1]; rfl
      ihave Haus := (BigSepL.bigSepL_impl (l := c.K.kvs)
          (Φ := fun _ (sv : KVNames) => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀)
          (Ψ := fun _ (sv : KVNames) => k8s_dist.k8sAuRWD sv c okS
            (delStep (mkeyL x.Key') (preD x) (rejD (sentV lD) x.HasReject' x.Reject'))
            iprop(dghostVar γt (DFrac.own 1) () ∗ ⧗ 1)
            (fun σ => iprop(contAt g0 x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 Φt ∗
              ansOk c (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 ∗
            ⌜OutRevsBelow (2 ^ 61) x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2⌝)))) $$ Hpfxs
      ihave Haus := Haus $$ []
      · imodintro
        iintro %k %sv %_ #Hp
        iapply k8s_dist.rwD_k8sAuRWD γ c hcd g0 sv γs γsh okS σ₀ l0 (sentV lD) (sentV lU) x hx
          Hgen.2.2.1 (Or.inl h1) _ hstep γt Φt
        iframe Hp Hinv Hl0 Hc
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(dghostVar γt (DFrac.own 1) () ∗ ⧗ 1)
          (fun σ => iprop(contAt g0 x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 Φt ∗
            ansOk c (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 ∗
            ⌜OutRevsBelow (2 ^ 61) x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2⌝))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt Htok Hr1 Haus] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_neg (show ¬ x.Kind' = W64 0 by rw [h1]; decide), if_pos h1]
        iframe Htok Hr1 Haus
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, HΦc, %Hy, #Hraw⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        exact absurd (by rw [Hxs]; rfl) Hok
      · isimp only [if_neg h4k] at HΦc
        iunfold callAt at HΦc
        isimp only [if_pos (Or.inr (Or.inl h1))] at HΦc
        rw [callOut, if_neg h4k] at Hy
        resolve3
        icases HΦc with ⟨HΦc, #Hans, %_Hob⟩
        ihave HΦc := contAt_plain' g0 x y _ Φt (by rw [Hy, kStep_plain]) $$ HΦc
        ihave #Hans : ansOk c y $$ [Hans]
        · rw [ansOk_plain' c y, Hy]; iexact Hans
        iapply (hfin y)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        iright; iframe Hraw Hans
        ipureintro; exact ⟨outRevsBelow_plain' (by rw [Hy, kStep_plain]) _Hob, wfailed_plain' Hy (kStep_wfailed' _ _ _ _)⟩
    · -- a `GuaranteedUpdate`: committed where the store hands the call's token
      have h4k : ¬ x.Kind' = W64 4 := by rw [h2]; decide
      imod dghostVar_alloc (GF := GF) () with ⟨%γt, Htok⟩
      imod inv_alloc callN ⊤ iprop((k8s_dist.linUD γ g0 (boxIn x) Φt ∗ £ 1) ∨
          dghostVar γt (DFrac.own 1) ()) $$ [HU Hlc1] with #Hci
      · inext
        ileft
        iframe Hlc1 HU
      ihave #Hc : k8s_dist.rwCallD γ g0 γt x Φt $$ []
      · iunfold k8s_dist.rwCallD; iexact Hci
      have hstep : ∀ ks, updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD (sentV lU) x) ks =
          (kStep (sentV lD) (sentV lU) x ks).1 := by
        intro ks; rw [kStep, if_neg (show ¬ x.Kind' = W64 0 by rw [h2]; decide),
          if_neg (show ¬ x.Kind' = W64 1 by rw [h2]; decide), if_pos h2]; rfl
      ihave Haus := (BigSepL.bigSepL_impl (l := c.K.kvs)
          (Φ := fun _ (sv : KVNames) => etcd_dist.kvPfxHP (GF := GF) sv regP γs okS γsh σ₀)
          (Ψ := fun _ (sv : KVNames) => k8s_dist.k8sAuRWD sv c okS
            (updStep (mkeyL x.Key') x.IgnoreNotFound' dzero (preD x) (updD (sentV lU) x))
            iprop(dghostVar γt (DFrac.own 1) () ∗ ⧗ 1)
            (fun σ => iprop(contAt g0 x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 Φt ∗
              ansOk c (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 ∗
            ⌜OutRevsBelow (2 ^ 61) x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2⌝)))) $$ Hpfxs
      ihave Haus := Haus $$ []
      · imodintro
        iintro %k %sv %_ #Hp
        iapply k8s_dist.rwD_k8sAuRWD γ c hcd g0 sv γs γsh okS σ₀ l0 (sentV lD) (sentV lU) x hx
          Hgen.2.2.1 (Or.inr h2) _ hstep γt Φt
        iframe Hp Hinv Hl0 Hc
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(dghostVar γt (DFrac.own 1) () ∗ ⧗ 1)
          (fun σ => iprop(contAt g0 x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 Φt ∗
            ansOk c (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 ∗
            ⌜OutRevsBelow (2 ^ 61) x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2⌝))
          (fun _ _ => k8s_dist.plainLD c γ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp hQL0 hQLP0 hQLr0)
        $$ [Htt Htok Hr1 Haus] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_neg (show ¬ x.Kind' = W64 0 by rw [h2]; decide),
          if_neg (show ¬ x.Kind' = W64 1 by rw [h2]; decide), if_pos h2]
        iframe Htok Hr1 Haus
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, HΦc, %Hy, #Hraw⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        exact absurd (by rw [Hxs]; rfl) Hok
      · isimp only [if_neg h4k] at HΦc
        iunfold callAt at HΦc
        isimp only [if_pos (Or.inr (Or.inr h2))] at HΦc
        rw [callOut, if_neg h4k] at Hy
        resolve3
        icases HΦc with ⟨HΦc, #Hans, %_Hob⟩
        ihave HΦc := contAt_plain' g0 x y _ Φt (by rw [Hy, kStep_plain]) $$ HΦc
        ihave #Hans : ansOk c y $$ [Hans]
        · rw [ansOk_plain' c y, Hy]; iexact Hans
        iapply (hfin y)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        iright; iframe Hraw Hans
        ipureintro; exact ⟨outRevsBelow_plain' (by rw [Hy, kStep_plain]) _Hob, wfailed_plain' Hy (kStep_wfailed' _ _ _ _)⟩
    · -- a `Get`: committed at the first firing at the prophesied revision
      have hk : ¬(x.Kind' = W64 0 ∨ x.Kind' = W64 1 ∨ x.Kind' = W64 2) := by
        rw [h3]; decide
      have hk0 : ¬ x.Kind' = W64 0 := fun h => hk (Or.inl h)
      have hk1 : ¬ x.Kind' = W64 1 := fun h => hk (Or.inr (Or.inl h))
      have hk2 : ¬ x.Kind' = W64 2 := fun h => hk (Or.inr (Or.inr h))
      have h4k : ¬ x.Kind' = W64 4 := by rw [h3]; decide
      imod dghostVar_alloc (GF := GF) (none : Option KVState) with ⟨%γc, Hγc⟩
      imod dghostVar_alloc (GF := GF) () with ⟨%γt, Htok⟩
      imod dghostVar_alloc (GF := GF) (none : Option w64) with ⟨%γp, Hγp⟩
      imod inv_alloc callN ⊤ iprop(
          (k8s_dist.linUD γ g0 (boxIn x) Φt ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option KVState)) ∨
          (∃ (σ : KVState) (R : w64), dghostVar γc DFrac.discard (some σ) ∗
            dghostVar γp DFrac.discard (some R) ∗ ⌜σ.rev = uint.nat R⌝ ∗
            ghostMapElem γ.r σ.rev DFrac.discard σ ∗
            ((contAt g0 x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 Φt ∗
              ansOk c (kStep (sentV lD) (sentV lU) x (c.abs σ)).2 ∗
            ⌜OutRevsBelow (2 ^ 61) x (kStep (sentV lD) (sentV lU) x (c.abs σ)).2⌝) ∨ dghostVar γt (DFrac.own 1) ())))
          $$ [HU Hlc1 Hγc] with #Hci
      · inext
        ileft
        iframe Hlc1 Hγc HU
      ihave #Hc : k8s_dist.getCallD γ c g0 (sentV lD) (sentV lU) γc γt γp x Φt $$ []
      · iunfold k8s_dist.getCallD; iexact Hci
      ihave Hmk := k8s_dist.getD_maker γ c hcd g0 c.K.kvs γs γsh okS σ₀ l0 (sentV lD) (sentV lU)
        γc γt γp x hx Hgen.2.2.1 h3 Φt $$ [Hγp]
      · iframe Hpfxs Hinv Hl0 Hc Hγp
      have hQr : ∀ (R m : w64) (σ : KVState),
          (fun (R : w64) (_ : w64) σ => k8s_dist.readQD c γc R σ) R m σ ⊢ (⌜kvWf c σ⌝ : IProp GF) := by
        intro R m σ
        unfold k8s_dist.readQD
        iintro ⟨%h, -⟩
        ipureintro; exact h.1
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(True) (fun _ => iprop(True))
          (fun R _ σ => k8s_dist.readQD c γc R σ) (fun _ => k8s_dist.plainLD c γ) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQr hQL0 hQLP0 hQLr0)
        $$ [Htt Hmk] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_neg h4k]
        iunfold k8s_dist.callPreD
        isimp only [if_neg hk0, if_neg hk1, if_neg hk2]
        iexact Hmk
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, HQc, %Hy, #Hraw⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        exact absurd (by rw [Hxs]; rfl) Hok
      · isimp only [if_neg h4k] at HQc
        iunfold callAt at HQc
        isimp only [if_neg hk] at HQc
        icases HQc with #HQc
        iunfold k8s_dist.readQD at HQc
        icases HQc with ⟨%Hwr, #Hbit⟩
        have hrev : σ.rev = uint.nat (W64 (σ.rev : Int)) := by
          have := Hwr.2
          simp only [W64, uint.nat, BitVec.toNat_ofInt]
          omega
        rw [callOut, if_neg h4k] at Hy
        resolve1
        ihave ⟨%σc, %Hs, #Hv⟩ := Hbit $$ %hrev
        iapply fupd_wp
        imod (getCallD_take γ c g0 (sentV lD) (sentV lU) γc γt γp x Φt σc) $$ [Htok Hlc2] with HΦc
        · iframe Hc Hv Htok Hlc2
        imodintro
        resolve2
        icases HΦc with ⟨HΦc, #Hans, %_Hob⟩
        ihave HΦc := contAt_plain' g0 x y _ Φt (by rw [Hy, k8s_dist.abs_sameL c Hs, kStep_plain]) $$ HΦc
        ihave #Hans : ansOk c y $$ [Hans]
        · rw [ansOk_plain' c y, Hy, k8s_dist.abs_sameL c Hs]; iexact Hans
        iapply (hfin y)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        iright; iframe Hraw Hans
        ipureintro; exact ⟨outRevsBelow_plain' (by rw [Hy, k8s_dist.abs_sameL c Hs, kStep_plain]) _Hob, wfailed_plain' Hy (kStep_wfailed' _ _ _ _)⟩
    · -- a list: committed at its first page's first firing where it may (`listCommitOk`)
      generalize htl : decide (xs.head? = some (W64 6)) = tl
      imod dghostVar_alloc (GF := GF) (none : Option KVState) with ⟨%γc, Hγc⟩
      imod dghostVar_alloc (GF := GF) () with ⟨%γt, Htok⟩
      imod dghostVar_alloc (GF := GF) (none : Option w64) with ⟨%γp, Hγp⟩
      imod inv_alloc callN ⊤ iprop(
          (k8s_dist.linUD γ g0 (boxIn x) Φt ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option KVState)) ∨
          (∃ (σ : KVState) (R : w64), dghostVar γc DFrac.discard (some σ) ∗
            dghostVar γp DFrac.discard (some R) ∗ ⌜listCommitOk x tl R σ⌝ ∗
            ghostMapElem γ.r σ.rev DFrac.discard σ ∗
            (contAt g0 x (lOut x σ) Φt ∨ dghostVar γt (DFrac.own 1) ())))
          $$ [HU Hlc1 Hγc] with #Hci
      · inext
        ileft
        iframe Hlc1 Hγc HU
      ihave #Hc : k8s_dist.listCallD γ g0 γc γt γp x tl Φt $$ []
      · iunfold k8s_dist.listCallD; iexact Hci
      ihave HmkQ := k8s_dist.listD_maker γ c hcd g0 c.K.kvs γs γsh okS σ₀ l0 γc γt γp x tl hx h4 Φt
        $$ [Hγp]
      · iframe Hpfxs Hinv Hl0 Hc Hγp
      ihave #HmkP := k8s_dist.listD_makerP γ c hcd g0 c.K.kvs γs γsh okS σ₀ l0 γc x tl $$ []
      · iframe Hpfxs Hinv Hl0
      wp_apply (wp_callD sp c (sentV lD) (sentV lU) x iprop(True) (fun _ => iprop(True))
          (fun _ _ => k8s_dist.plainLD c γ) (k8s_dist.listQD c γ γc x tl) listP okS
          hc hrp hdi hvi hAs hse htb hnr hokS hkey' hpp' hx Hgen.2.2.1 Hgen.2.2.2.1 hQp
          (fun R σ => k8s_dist.listQD_callPure c γ γc x tl R σ)
          (fun R σ σ' => k8s_dist.listQDP_pure c γ γc x tl R σ σ')
          (fun R σ => (k8s_dist.listQD_pure c γ γc x tl R σ).trans (by iintro %h; ipureintro; omega))) $$ [Htt HmkQ] as %y ⟨Htt, Hy, #Hcp, %Hpv⟩
      · iframe Htt
        iframe #
        isimp only [if_pos h4]
        iunfold listPre
        iframe HmkQ HmkP
      ihave #Hrc := rawCompOk_of_callCompP x y Hpv $$ Hcp
      icases Hy with (%Hy | ⟨%σ, HQc, %Hy, #Hraw⟩)
      · obtain ⟨r, rfl⟩ := setRaw_of_plain' Hy.1
        resolve3
        exact absurd (by rw [Hxs]; rfl) Hok
      · isimp only [if_pos h4] at HQc
        icases HQc with ⟨%R, #HQc, %HRy⟩
        ihave %Hrb : ⌜σ.rev + 2 < 2 ^ 63⌝ $$ [HQc]
        · iunfold k8s_dist.listQD at HQc
          icases HQc with ⟨%σc, %Hs, %Hw, -⟩
          ipureintro
          rw [← Hs.kvs_rev.2]; exact Hw.2.2.2.1
        ihave %Hob : ⌜OutRevsBelow (2 ^ 61) x (lOut x σ)⌝ $$ [HQc]
        · iunfold k8s_dist.listQD at HQc
          icases HQc with ⟨%σc, %Hs, %Hw, -⟩
          ipureintro
          rw [← k8s_dist.lOut_sameL x Hs]
          exact outRevsBelow_lOut c x σc _ Hw.2.1 (k8s_dist.keysOkP_shortP σc Hw.2.2.1) Hw.2.2.2.2.1
            Hw.2.2.2.2.2 (Nat.pow_le_pow_right (by decide) (by decide))
        have hrev : σ.rev = uint.nat (W64 (σ.rev : Int)) := by
          simp only [W64, uint.nat, BitVec.toNat_ofInt]
          omega
        rw [callOut, if_pos h4] at Hy
        resolve1
        have htl' : decide (y.Err' = W64 6) = tl := by
          rw [← htl, Hxs]; simp only [List.head?_cons, Option.some.injEq]
        subst htl'
        iapply fupd_wp
        imod (k8s_dist.listD_commit_proph c γ g0 γc γt γp x Φt R σ y hx h4 Hy HRy hrev)
          $$ [Htok Hlc2] with HΦc
        · iframe Hc HQc Htok Hlc2
        imodintro
        resolve2
        ihave HΦc : contAt g0 x y Φt $$ [HΦc]
        · iapply (contAt_plain' g0 x y (lOut x σ) Φt (by rw [lOut_plain, Hy]))
          iexact HΦc
        have hN : y.Name' = [] := by
          have h := congrArg Output.Name' Hy
          simp only [plainOut] at h
          rw [h]; exact lOut_name x σ
        ihave #Hans : ansOk c y $$ []
        · unfold ansOk
          rw [if_neg (fun h => h.2 hN)]
          itrivial
        iapply (hfin y)
        iframe HΦc Htt
        isplitr
        · iexact Hrc
        iright; iframe Hraw Hans
        ipureintro; exact ⟨outRevsBelow_plain' (by rw [lOut_plain, Hy]) Hob, wfailed_plain' Hy (lOut_wfailed' _ _)⟩

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
