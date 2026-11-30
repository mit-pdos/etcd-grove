/-
Lean-first (no Rocq counterpart).

# The vocabulary of `RunStore.spec` (k8s-dist K8-32, `notes/k8s-dist-k8-scope.md`, "Handoff K8-32")

- `storeDoOk c g0 libState E addrsL cd`: **the API servers' contract** at the seeded store `g0`, what the
  orchestrator's `apply` closure needs of `remote.Do(addrs[j], in, cd, StoreAttempt)` for client `j`: for an input
  `x` `Gen` made (`GenInA`, `FloorOk` at `g0`'s revision, `cachedIn c x`), an operation logically atomic against
  lintest's state `libState` over the driver's model with foreign revisions (`pMF g0 decOp`), answering a
  `StoreOut` whose `Out` the model cannot tell from the committed answer, `storeIoOk g0` (the plain half of `ioOk` at
  `k8setcd3S g0`, D2: nothing on the answer's `Raw`), every revision it names below `storeRevBound` (`OutRevsBelow`), at most 200 decoded events in an unfailed
  watch's answer (`consume.spec`'s `maxEvents` bound, carried by `Serve`: coordinator, K8-43), a `Compacted`
  flag only on a read at an explicit old (`pastReadPubL`) or pinned (`pinnedReadL`) revision, and the cache fact
  `Record` takes. `Serve.spec`'s post, carried over `remote.Serve`/`remote.Do` and the codec (K10's).
- `storeObsOk obs`: the observer's hooks run and keep the history they are shown.
- `storeRevBound = 2^61`: **K10's revision law** (statement packet D7(a); coordinator's decision, K8-34): the
  store's revision stays below it during the run (time receipts bound it far lower). `RunStore.spec` assumes it of
  the seeds' revision `r2`, and `storeDoOk` of every answer (`OutRevsBelow`: each revision an answer names is at
  most the store's revision then). With the inputs' revisions below `2^62` (`InRevsBelow`: a cached revision below
  `2^61` plus at most 200), every operation of the history has `CheckShared.spec`'s `RevsBelow`
  (`revsBelow_of`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.SharedPend
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Cache
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Inv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.ExportL
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SeedSharedDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.SharedModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj Seeded)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- **K10's revision law** (see the file header): the store's revision stays below `2^61` during the run. -/
abbrev storeRevBound : Nat := 2 ^ 61

/-- **`RevsBelow` from the two halves.** -/
theorem revsBelow_of (x : Input) (y : Output) (ho : OutRevsBelow storeRevBound x y)
    (hi : InRevsBelow (2 ^ 62) x y) : RevsBelow x y := by
  obtain ⟨hrv, hw, hnw⟩ := ho
  obtain ⟨hmin, hpre⟩ := hi
  have hB : storeRevBound < 2 ^ 62 := by decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega⟩ <;> simp only [List.mem_range]
  · exact hmin
  · exact hpre
  · intro h5 hf evs hd e he ht; have := hw h5 hf evs hd e he (by omega); omega
  · intro h5
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hnw h5
    refine ⟨by omega, by omega, fun _ => by omega, fun h4' h0 os hos o ho => ?_, fun o hm hu => ?_⟩
    · have := h3 h4' h0 os hos o ho; omega
    · have := h4 o hm hu; omega

/-- **`HistoryRevs`'s `RecBelow` of an operation** (ledger 2026-11-28, "`HistoryRevs` / `CheckShared`:
`RevsLBelow`"): from `storeDoOk`'s `OutRevsBelow`, `Gen`'s `InRevsBelow` and `Gen`'s cached-object bound. -/
theorem recBelow_of (x : Input) (y : Output) (ho : OutRevsBelow storeRevBound x y)
    (hi : InRevsBelow (2 ^ 62) x y) (hc : x.UseCached' = true → uint.nat x.Cached'.ResourceVersion' < 2 ^ 62) :
    RecBelow (2 ^ 62) x y := by
  obtain ⟨hrv, hw, hnw⟩ := ho
  obtain ⟨hmin, hpre⟩ := hi
  have hB : storeRevBound < 2 ^ 62 := by decide
  refine ⟨hmin, hpre, hc, ?_, ?_⟩
  · intro h5 hf evs hd e he ht; have := hw h5 hf evs hd e he ht; omega
  · intro h5
    obtain ⟨h1, h2, -, -, h6, h7⟩ := hnw h5
    refine ⟨by omega, by omega, by omega, fun _ => by omega, fun h4' h0 os hos o ho => ?_⟩
    have := h7 h4' h0 os hos o ho; omega

/-- **An answer's facts at the seeded store `g0`** (D2, 2026-11-29): the plain half of `k8setcd3S`'s `ioOk`, without
its `rawOk`/`wrawOk` disjuncts on the answer's `Raw` (which only Kubernetes' checker read, and the wire no longer
sends): a watch's answer is not a "too large resource version" error and its resource version fits, and the input is
one `Gen` makes (`GenInA`) above the floor (`FloorOk`). -/
def storeIoOk (g0 : HSt) (x : Input) (y : Output) : Prop :=
  (x.Kind' = W64 5 → y.Err' ≠ W64 4 ∧ ∀ n, parseRVD x.MinRV' = some n → uint.Z n < 2 ^ 63) ∧
    GenInA x ∧ FloorOk g0.st.rv x

/-- `k8setcd3S`'s `ioOk` gives `storeIoOk`. -/
theorem storeIoOk_of_k8s (g0 : HSt) (x : Input) (y : Output) :
    (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) ⊢ ⌜storeIoOk g0 x y⌝ := by
  dsimp only [k8setcd3S]
  iintro ⟨%x', %y', %h, -, -⟩
  ipureintro
  obtain ⟨hi, ho, hw, hg, hf⟩ := h
  have hx : x = x' := Input_intoVal_inj (sem := sem) (package_sem := package_sem)
    (GoInterfaceOk.mk.inj (GoInterface.ok.inj hi)).2
  have hy : y = y' := Output_intoVal_inj (sem := sem) (package_sem := package_sem)
    (GoInterfaceOk.mk.inj (GoInterface.ok.inj ho)).2
  subst hx hy
  exact ⟨hw, hg, hf⟩

/-- **The API servers' contract at the seeded store `g0`** (see the file header). -/
def storeDoOk (c : StoreCfg GF DObj) (g0 : HSt) (libState : linkv.PSet HSt Input → IProp GF) (E : CoPset)
    (addrsL : List GoString) (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec) : IProp GF :=
  iprop(□ ∀ (a : GoString) (x : Input), ⌜addrsL[sint.nat x.Client']? = some a⌝ -∗
    {{ ⌜GenInA x ∧ FloorOk g0.st.rv x⌝ ∗ cachedIn c x ∗ threadTok }} <<{ ∀∀ S, libState S }>>
      (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.remote.Do)) (Val #a))
        (Val #(interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Input.ty #x))) (Val #cd))
        (Val github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreAttempt)) @@ E
    <<{ ∃∃ S' o, libState S' ∗ ⌜(pMF g0 decOp).step S (boxIn x, o) = some S'⌝ }>>
    {{ (v : GoInterface), RET #v; ∃ so : github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut,
        ⌜v = interface.mkOk github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreOut.ty #so⌝ ∗
        ⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut so.Out') = (pMF g0 decOp).step s (boxIn x, o)⌝ ∗
        ⌜storeIoOk g0 x so.Out'⌝ ∗
        ⌜OutRevsBelow storeRevBound x so.Out'⌝ ∗
        ⌜x.Kind' = W64 5 → so.Out'.WFailed' = false → ((decWEventsL so.Out'.WEvents').getD []).length ≤ 200⌝ ∗
        ⌜so.Compacted' = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∗
        (⌜x.Kind' ≠ W64 5 ∧ so.Out'.Err' = W64 0 ∧ so.Out'.Name' ≠ []⌝ -∗ cachedObjOk c (objOfL so.Out')) ∗
        threadTok }})

/-- **The observer's hooks** (see the file header): `Ready` runs; `History`, unless nil, runs on the seeded
store and the history slice and gives the slice back. -/
def storeObsOk (obs : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Observer) : IProp GF :=
  iprop({{ True }} (App (Val #obs.Ready') (Val #())) {{ RET #(); True }} ∗
    (⌜obs.History' = func.nil⌝ ∨
      ∀ (s : Seeded) (sl : GoSlice) (lops : List github_com.anishathalye.porcupine.Operation),
        {{ sl ↦* lops }} (App (App (Val #obs.History') (Val #s)) (Val #sl)) {{ RET #(); sl ↦* lops }}))

end defs

end k8s_dist
end EtcdGrove
end Perennial
