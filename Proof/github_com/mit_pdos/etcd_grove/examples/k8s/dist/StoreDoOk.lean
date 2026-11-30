/-
Lean-first (no Rocq counterpart).

# k8s-dist K10-13: the API servers' contract `storeDoOk` from `Do.spec_svc` (K10-9's chain, the final step)

`storeDoOk_of_Do`: `storeDoOk c g0 (pendDLib γl g0) pendDE addrsL cd` (`RunStore.spec`'s premise) at the store's service
`storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)`, from `Do.spec_svc` (a hypothesis: `remote`'s spec), the server
side's facts (`Hsrv`, `Hunk`: named hypotheses, `StoreDo.lean`), the addresses' unlimited budgets (`Hbud`) and
`Do.spec_svc`'s persistent resources (`isPkgInit`, `mapCtx`, `svcAddr` of each address, `pendCtxD`, `doCodecOk`).
The client's choice is `pendD_choice` with `K o_c` what lintest's atomic update gives when committed with `o_c`
(`storeDoOk`'s post at `o_c`), the credit it needs from `Do.spec_svc`'s choice (fix (B), K10-13); the posts by
`storeDo_post_known`/`storeDo_post_unk`. `storeDoOk_of_Do_codec`: the same with `doCodecOk` from
`StoreCodec.spec` (the codec value `cd` returned by `StoreCodec()`).
-/
module

public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Do
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreDo
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProofMode k8s k8s_etcd3 Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)
open github_com.mit_pdos.etcd_grove.examples.k8s.dist (StoreOut)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [package_sem' : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- `storeDoOk`'s post for the input `x` committed at `oc`, of the returned value `v`. -/
def storeDoPost (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc v : GoInterface) : IProp GF :=
  iprop(∃ so : StoreOut,
    ⌜v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut.ty #so⌝ ∗
    ⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut so.Out') = (pMF g0 decOp).step s (boxIn x, oc)⌝ ∗
    ⌜storeIoOk g0 x so.Out'⌝ ∗
    ⌜OutRevsBelow storeRevBound x so.Out'⌝ ∗
    ⌜x.Kind' = W64 5 → so.Out'.WFailed' = false → ((decWEventsL so.Out'.WEvents').getD []).length ≤ 200⌝ ∗
    ⌜so.Compacted' = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∗
    (⌜x.Kind' ≠ W64 5 ∧ so.Out'.Err' = W64 0 ∧ so.Out'.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL so.Out')) ∗
    threadTok)

theorem storeDoPost_intro (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc v : GoInterface) :
    (∃ so : StoreOut, ⌜v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut.ty #so⌝ ∗
        ansPost c g0 x oc so.Out' so.Compacted') ∗ threadTok ⊢ storeDoPost c g0 x oc v := by
  unfold ansPost storeDoPost
  iintro ⟨⟨%so, %hv, %h1, %h2, %h3, %h4, %h5, Hc⟩, Htt⟩
  iexists so
  isplitr
  · ipureintro; exact hv
  isplitr
  · ipureintro; exact h1
  isplitr
  · ipureintro; exact h2
  isplitr
  · ipureintro; exact h3
  isplitr
  · ipureintro; exact h4
  isplitr
  · ipureintro; exact h5
  isplitl [Hc]
  · iexact Hc
  · iexact Htt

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

/-- **The API servers' contract from `Do`** (see the file header). -/
theorem storeDoOk_of_Do (wp_Do : Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := SOut))
    (c : StoreCfg GF DObj) (g0 : HSt) (γ : KNames) (γl γp : GName) (addrsL : List GoString)
    (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec)
    (factsOf : Input → SOut → IProp GF) (srvOk : Input → GoInterface → SOut → IProp GF)
    (Hsrv : ∀ x oc o, srvOk x oc o ⊢ srvAnsOk c g0 x oc o)
    (Hunk : ∀ x o, factsOf x o ⊢ ⌜SOut.isUnk o = true⌝ -∗ soFacts c g0 x (ouOf x) o)
    (Hbud : ∀ a ∈ addrsL, ρ.bud a = none) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote -∗
      mapCtx (Gg := hG.goose_globalGS) (I := Input) -∗
      ([∗list] a ∈ addrsL, svcAddr (Gg := hG.goose_globalGS)
        (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).toRSvc a) -∗
      pendCtxD γ γl γp g0 -∗
      doCodecOk (hG := hG) (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)) cd -∗
      storeDoOk c g0 (pendDLib γl g0) pendDE addrsL cd := by
  iintro #Hinit #Hm #Has #Hinv #Hcd
  iunfold storeDoOk
  imodintro
  iintro %a %x %hax
  imodintro
  iintro %Φ' ⟨%hg, #Hc, Htt⟩ HAU
  ihave #Hin := storeInOk_intro c g0 x hg $$ Hc
  ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun _ a => svcAddr (Gg := hG.goose_globalGS)
    (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).toRSvc a) hax $$ Has
  have hbud : ρ.bud a = none := Hbud a (List.mem_of_getElem? hax)
  let K : GoInterface → IProp GF := fun oc => iprop(∀ v : GoInterface, storeDoPost c g0 x oc v -∗ Φ' #v)
  wp_apply wp_Do (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)) a
      (interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Input.ty #x) x
      (fun o => iprop(∃ oc, srvOk x oc o ∗ K oc)) (K (ouOf x)) (factsOf x) cd (W64 30000000000)
      $$ [HAU] as %v Hv
  · iframe Hm Ha Hcd
    isplitr
    · dsimp only [storeSvc]
      ipureintro; rfl
    isplitr
    · iapply budUnits_none a hbud readTries
    isplitr
    · cases hw : isWriteL x
      · simp only [show (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).isWrite x = isWriteL x from rfl, hw,
          Bool.false_eq_true, ↓reduceIte]
        rw [show (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).upd = storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk
          from rfl]
        iapply storeUpdD_read γ γl γp g0 factsOf (storeInOk c g0) srvOk x hw
        isplitr
        · iexact Hinv
        · imodintro; iexact Hin
      · simp only [show (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).isWrite x = isWriteL x from rfl, hw,
          ↓reduceIte]
        itrivial
    iintro %known %bs Hlc
    rw [show (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).upd = storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk from rfl]
    iapply (pendD_choice γ γl γp g0 factsOf (storeInOk c g0) srvOk
      (fun bs o => (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).encOut o = bs ∧
        (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).isUnk o = false) x (ouOf x) K
      (unkSO_choiceW (sem := sem) (package_sem := package_sem) x)
      (unkSO_choiceR (sem := sem) (package_sem := package_sem) g0 x)) $$ Hinv Hin Hlc [HAU]
    inext
    unfold linAUD
    dsimp only [K, storeDoPost]
    iexact HAU
  icases Hv with (⟨%o, Hrcv, %hu, %oc, Hs, HK⟩ | ⟨HK, Hu⟩)
  · ihave Hs := Hsrv x oc o $$ Hs
    ihave Hp := storeDo_post_known (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk) c g0 x oc v o $$ [Hs Hrcv]
    · isplitl [Hs]
      · iexact Hs
      · dsimp only [storeSvc]
        iexact Hrcv
    iapply HK
    iapply storeDoPost_intro
    iframe Hp Htt
  · ihave Hp := storeDo_post_unk (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk) c g0 factsOf Hunk x v hg $$ [Hu]
    · dsimp only [storeSvc]
      iexact Hu
    iapply HK
    iapply storeDoPost_intro
    iframe Hp Htt

/-- **The contract for `StoreCodec()`'s codec**: `storeDoOk_of_Do` with `doCodecOk` from `StoreCodec.spec` (its
codec is the store service's for every slot update, here `storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk`). -/
theorem storeDoOk_of_StoreCodec [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (wp_Do : Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := SOut))
    (wp_StoreCodec : StoreCodec.spec (GF := GF) (hG := hG))
    (c : StoreCfg GF DObj) (g0 : HSt) (γ : KNames) (γl γp : GName) (addrsL : List GoString)
    (factsOf : Input → SOut → IProp GF) (srvOk : Input → GoInterface → SOut → IProp GF)
    (Hsrv : ∀ x oc o, srvOk x oc o ⊢ srvAnsOk c g0 x oc o)
    (Hunk : ∀ x o, factsOf x o ⊢ ⌜SOut.isUnk o = true⌝ -∗ soFacts c g0 x (ouOf x) o)
    (Hbud : ∀ a ∈ addrsL, ρ.bud a = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote ∗
        mapCtx (Gg := hG.goose_globalGS) (I := Input) ∗
        ([∗list] a ∈ addrsL, svcAddr (Gg := hG.goose_globalGS)
          (storeSvc (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk)).toRSvc a) ∗
        pendCtxD γ γl γp g0 }}
      (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec)) (Val #()))
    {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd;
        storeDoOk c g0 (pendDLib γl g0) pendDE addrsL cd }} := by
  iintro %Φ ⟨#Hinitd, #Hinit, #Hm, #Has, #Hinv⟩ HΦ
  wp_apply wp_StoreCodec (storeUpdD γ γl γp g0 factsOf (storeInOk c g0) srvOk) as %cd #Hcd
  iapply HΦ
  iapply (storeDoOk_of_Do wp_Do c g0 γ γl γp addrsL cd factsOf srvOk Hsrv Hunk Hbud) $$ Hinit Hm Has Hinv Hcd

end proof

end k8s_dist
end EtcdGrove
end Perennial
