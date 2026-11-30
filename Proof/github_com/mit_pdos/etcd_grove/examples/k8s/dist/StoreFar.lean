/-
Lean-first (no Rocq counterpart).

# k8s-dist K12b-11: the store's far side (S6, plan (a): the far op's pieces)

`StoreNode`'s operation `op(sys, in) = Serve(s, in)` is `remote.Serve`'s `svcOp` at the store's service
`storeSvc (storeUpdD γ γl γp g0 factsOf inOk srvOk)`. Its pieces, proved here over the slot update:
- `storeUpdD_au`: the slot update gives its input facts (`□ inOk i`, `Serve`'s input premise when `inOk` is
  `storeInOk`) and `Serve`'s linearization point over `kStateD` (mask `drvED`), from each of its branches:
  commit (lintest's update commits at the far firing, `pendD_fire_commit`), landing (the pending write's
  token consumed, `pendD_fire_land`), no commit (a read's far firing, `pendD_fire_read`); what the commit leaves
  is `Φ o'` of every answer `o'` with `srvOk i o o'` at the committed `o` (the facts hypothesis `Hf` turns
  `srvOk` into `factsOf` for the other two branches).
- `storeServe_op`: `Serve(sp, x)` at a machine's configuration `cfgWith c …` (its triple, `Serve.spec`'s
  conclusion, a hypothesis) runs the slot update `storeUpdD` at the orchestrator's `c` (`inOk := storeInOk c g0`,
  `srvOk := srvFacts c g0`, the heap-free facts `Serve`'s `srvAnsOk` gives, K12b-30) and returns a boxed answer with `storeSvc`'s `ovAt` and `Φ`: the body of `StoreNode`'s
  operation (`svcOp`), but the closure's own steps.
- `storeServe_ans`: `Serve`'s post at the far side's output `y` (with `rawCompOk`'s `b`) gives `storeSvc`'s
  `ovAt` of `SOut.ofOut y b` (its `compacted` triple from `compacted.spec`) and `srvAnsOk` at the committed `o`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreDo
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compacted
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Serve
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreShares

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_etcd3
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

include hG sem package_sem in
/-- A defined step at `boxIn i` decodes to `i`. -/
theorem pMF_step_dec (g0 : HSt) (S S' : linkv.PSet HSt Input) (i : Input) (o : GoInterface)
    (h : (pMF g0 decOp).step S (boxIn i, o) = some S') : ∃ a, decOp (boxIn i, o) = some (i, a) := by
  simp only [pMF] at h
  obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.mp h
  have hex : ∃ q : Input × Output, (boxIn i, o) = (boxIn q.1, boxOut q.2) := by
    refine Classical.byContradiction fun hn => ?_
    unfold decOp at hp
    rw [dif_neg hn] at hp
    cases hp
  obtain ⟨⟨x', y⟩, he⟩ := hex
  have ho : o = boxOut y := congrArg Prod.snd he
  subst ho
  exact ⟨_, decOp_box (hG := hG) (sem := sem) (package_sem := package_sem) i y⟩

/-- The invariant's namespace is outside `Serve`'s mask. -/
theorem pendDN_drvED : (↑pendDN : CoPset) ⊆ ⊤ \ drvED := by
  intro p hp
  simp only [drvED, drvE, Std.LawfulSet.mem_diff, Std.LawfulSet.mem_union]
  refine ⟨CoPset.mem_full, ?_⟩
  rintro ((((h | h) | h) | h) | h) <;> exact ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩

variable {O : Type}

/-- **The slot update at the far side** (see the file header). -/
theorem storeUpdD_au (γ : KNames) (γl γp : GName) (g0 : HSt) (factsOf : Input → O → IProp GF)
    (inOk : Input → IProp GF) (srvOk : Input → GoInterface → O → IProp GF) (i : Input) (Φ : O → IProp GF)
    (Hf : ∀ oc o, srvOk i oc o ⊢ factsOf i o) :
    storeUpdD γ γl γp g0 factsOf inOk srvOk i Φ ⊢ □ inOk i ∗
      ▷ |={⊤ \ drvED, ∅}=> ∃ S, kStateD γ g0 S ∗ ∀ S' o,
        (kStateD γ g0 S' ∗ ⌜(pMF g0 decOp).step S (boxIn i, o) = some S' ∧ ∃ cf, S' cf ∧ NoWrap cf⌝) -∗
          |={∅, ⊤ \ drvED}=> ∀ o', srvOk i o o' -∗ Φ o' := by
  iintro Hu
  iunfold storeUpdD at Hu
  icases Hu with ⟨#Hinv, #Hin, Hb⟩
  isplitr
  · imodintro; iexact Hin
  iunfold pendCtxD at Hinv
  icases Hb with (⟨%hr, #HΦ⟩ | ⟨%n, Htok, HΦ⟩ | ⟨%K, HU, HΦ⟩)
  · -- no commit: a read's far firing
    inext
    iinv Hinv with >Hi Hclose
    · exact pendDN_drvED
    iunfold pendDBody at Hi
    icases Hi with ⟨%Sf, %Sl, %M, %nx, Hf, Hl, HM, %Hok⟩
    ihave ⟨Hf, %HSf⟩ := kStateD_closed γ g0 Sf $$ Hf
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ (⊤ \ drvED) \ ↑pendDN from
      Std.LawfulSet.empty_subset)) with Hclose1
    imodintro
    iexists Sf
    iframe Hf
    iintro %S' %o ⟨Hf, %Hst⟩
    obtain ⟨Hst, Hlive⟩ := Hst
    obtain ⟨a, hd⟩ := pMF_step_dec (hG := hG) (sem := sem) (package_sem := package_sem) g0 Sf S' i o Hst
    ihave Hb := pendD_fire_read γ γl γp g0 Hok hd hr HSf Hst Hlive $$ [Hf Hl HM]
    · iframe
    imod Hclose1 with -
    imod Hclose $$ [Hb] with -
    · inext; iexact Hb
    imodintro
    iintro %o' Hs
    iapply HΦ
    iapply Hf $$ Hs
  · -- landing: the pending write's late firing
    inext
    iinv Hinv with >Hi Hclose
    · exact pendDN_drvED
    iunfold pendDBody at Hi
    icases Hi with ⟨%Sf, %Sl, %M, %nx, Hf, Hl, HM, %Hok⟩
    ihave ⟨Hl, %HSl⟩ := pendDLib_closed γl g0 Sl $$ Hl
    imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ (⊤ \ drvED) \ ↑pendDN from
      Std.LawfulSet.empty_subset)) with Hclose1
    imodintro
    iexists Sf
    iframe Hf
    iintro %S' %o ⟨Hf, %Hst⟩
    obtain ⟨Hst, Hlive⟩ := Hst
    obtain ⟨a, hd⟩ := pMF_step_dec (hG := hG) (sem := sem) (package_sem := package_sem) g0 Sf S' i o Hst
    imod (pendD_fire_land γ γl γp g0 Hok hd HSl Hst Hlive) $$ [Hf Hl HM Htok] with Hb
    · iframe
    imod Hclose1 with -
    imod Hclose $$ [Hb] with -
    · inext; iexact Hb
    imodintro
    iintro %o' Hs
    iapply HΦ
    iapply Hf $$ Hs
  · -- commit: lintest commits at the far firing
    inext
    iinv Hinv with >Hi Hclose
    · exact pendDN_drvED
    iunfold pendDBody at Hi
    icases Hi with ⟨%Sf, %Sl, %M, %nx, Hf, Hl, HM, %Hok⟩
    imod (fupd_mask_subseteq pendDE_sub) with Hclose1
    iunfold linAUD at HU
    imod HU with ⟨%S0, H0, HK⟩
    imodintro
    iexists Sf
    iframe Hf
    iintro %S' %o ⟨Hf, %Hst⟩
    obtain ⟨Hst, Hlive⟩ := Hst
    imod (pendD_fire_commit γ γl γp g0 Hok Hst Hlive) $$ [Hf Hl HM H0] with ⟨%S'', %Hs, H0, Hb⟩
    · iframe
    imod HK $$ [H0] with HK
    · iframe H0; ipureintro; exact Hs
    imod Hclose1 with -
    imod Hclose $$ [Hb] with -
    · inext; iexact Hb
    imodintro
    iintro %o' Hs
    iapply HΦ $$ Hs HK

/-- **`Serve`'s answer at the far side** (see the file header): its post at the output `y` (but `threadTok`) gives
`storeSvc`'s `ovAt` of the boxed `y` at `SOut.ofOut y b` (`b` from `rawCompOk`, `compacted`'s triple from
`compacted.spec`) and `srvAnsOk` at the committed `oc`. -/
theorem storeServe_ans [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (wp_compacted : compacted.spec (GF := GF) (hG := hG))
    (upd : Input → (SOut → IProp GF) → IProp GF) (c : StoreCfg GF DObj) (g0 : HSt) (x : Input)
    (oc : GoInterface) (y : Output) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      ⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, oc)⌝ ∗
      (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) ∗
      ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
      ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ ∗ ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗
      (∃ b, rawCompOk x y.Raw' b) ∗
      (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) ⊢
    ∃ o, (storeSvc upd).ovAt (interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Output.ty #y) o ∗
      srvAnsOk c g0 x oc o := by
  iintro ⟨#Hinit, %hs, Hio, %hcap, %hwf, %hrb, ⟨%b, #Hrc⟩, Hc⟩
  iexists (SOut.ofOut y b)
  isplitr [Hio Hc]
  · dsimp only [storeSvc]
    iexists y
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iintro !> %Φ - HΦ
    iunfold rawCompOk at Hrc
    icases Hrc with ⟨-, #Hr⟩
    wp_apply wp_compacted y.Raw' b $$ []
    · iframe #
    rw [show (SOut.ofOut y b).Compacted = b from rfl]
    iapply HΦ $$ []
    itrivial
  · have h := srvAnsOk_of_serve (GF := GF) c g0 x oc (SOut.ofOut y b) y rfl
    rw [show (SOut.ofOut y b).Compacted = b from rfl] at h
    iapply h
    iframe Hio Hc Hrc
    ipureintro; exact ⟨hs, hcap, hwf, hrb⟩

/-- The store's input facts (`storeUpdD`'s `inOk`): `Serve`'s input premise `kInOk` at the store's configuration
`c` and the seeded floor, which the client's precondition (`storeDoOk`'s) gives and the update carries. -/
def storeInOk (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) : IProp GF := kInOk c g0.st.rv (boxIn x)

instance storeInOk_persistent (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) :
    Persistent (storeInOk (GF := GF) c g0 x) := by
  unfold storeInOk; infer_instance

theorem storeInOk_intro (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (hg : GenInA x ∧ FloorOk g0.st.rv x) :
    cachedIn (GF := GF) c x ⊢ storeInOk c g0 x := by
  unfold storeInOk kInOk
  iintro #Hc
  iexists x
  isplitr
  · ipureintro; exact ⟨rfl, hg.1, hg.2⟩
  · iexact Hc

/-- `Serve`'s triple at the store `sp` and configuration `c` (`Serve.spec`'s conclusion, past its resources). -/
def serveOk (γ : KNames) (sp : Loc) (c : StoreCfg GF DObj) (g0 : HSt) : IProp GF :=
  iprop(∀ x : Input,
      {{ kInOk c g0.st.rv (boxIn x) ∗ threadTok }} <<{ ∀∀ S, kStateD γ g0 S }>>
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Serve))
          (Val #(interface.mkOk (go.GoType.PointerType
            k8s_io.apiserver.pkg.storage.etcd3.store.ty) #sp))) (Val #x)) @@ drvED
      <<{ ∃∃ S' o, kStateD γ g0 S' ∗
          ⌜(pMF g0 decOp).step S (boxIn x, o) = some S' ∧ ∃ cf, S' cf ∧ NoWrap cf⌝ }>>
      {{ (y : Output), RET #y;
        ⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, o)⌝ ∗
        (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) ∗
        ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
        ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ ∗ ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗
        (∃ b, rawCompOk x y.Raw' b) ∗
        (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL y)) ∗ threadTok }})

instance serveOk_persistent (γ : KNames) (sp : Loc) (c : StoreCfg GF DObj) (g0 : HSt) :
    Persistent (serveOk (GF := GF) γ sp c g0) := by
  unfold serveOk; infer_instance

/-- **`Serve` as the store's far operation** (see the file header). -/
theorem storeServe_op [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (wp_compacted : compacted.spec (GF := GF) (hG := hG))
    (γ : KNames) (γl γp : GName) (g0 : HSt) (c : StoreCfg GF DObj) (kc cl : Loc) (K : K8sEtcd GF) (mt lt : Loc)
    (upd : Input → (SOut → IProp GF) → IProp GF) (sp : Loc) (x : Input) (Φ : SOut → IProp GF) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist -∗
      serveOk γ sp (cfgWith c kc cl K mt lt) g0 -∗
      {{ threadTok ∗ storeUpdD γ γl γp g0 (fun x o => iprop(∃ oc, srvFacts c g0 x oc o)) (storeInOk c g0)
          (srvFacts c g0) x Φ }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Serve))
          (Val #(interface.mkOk (go.GoType.PointerType
            k8s_io.apiserver.pkg.storage.etcd3.store.ty) #sp))) (Val #x))
      {{ (y : Output), RET #y; threadTok ∗ ∃ o, (storeSvc upd).ovAt
          (interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Output.ty #y) o ∗ Φ o }} := by
  iintro #Hinit #HS !> %Φr ⟨Htt, Hu⟩ HΦr
  ihave ⟨#Hin, HAU⟩ := storeUpdD_au γ γl γp g0 (fun x o => iprop(∃ oc, srvFacts c g0 x oc o)) (storeInOk c g0)
    (srvFacts c g0) x Φ (fun oc o => by iintro H; iexists oc; iexact H) $$ Hu
  iunfold serveOk at HS
  iapply HS $$ %x [Htt] [HAU HΦr]
  · iframe Htt
    rw [← kInOk_cfgWith c g0.st.rv (boxIn x) kc cl K mt lt]
    iunfold storeInOk at Hin
    iexact Hin
  inext
  imod HAU with ⟨%S, HS0, Hcl⟩
  imodintro
  iexists S
  iframe HS0
  iintro %S' %o Hb
  imod Hcl $$ %S' %o Hb with HR
  imodintro
  iintro %y ⟨%hs, Hio, %hcap, %hwf, %hrb, Hrc, Hc, Htt⟩
  ihave ⟨%o', Hov, Hsrv⟩ := storeServe_ans wp_compacted upd (cfgWith c kc cl K mt lt) g0 x o y $$ [Hio Hrc Hc]
  · iframe Hinit Hio Hrc Hc
    ipureintro; exact ⟨hs, hcap, hwf, hrb⟩
  iapply HΦr
  iframe Htt
  iexists o'
  iframe Hov
  iapply HR
  iapply srvAnsOk_srvFacts c g0 x o o'
  rw [srvAnsOk_cfgWith c g0 x o o' kc cl K mt lt]
  iexact Hsrv

end defs

end k8s_dist
end EtcdGrove
end Perennial
