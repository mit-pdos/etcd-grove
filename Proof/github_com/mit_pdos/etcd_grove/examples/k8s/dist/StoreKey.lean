/-
Lean-first (no Rocq counterpart).
# k8s-dist K12b-30 (R2): the store's key, and the key forms of the shared store predicates

`notes/k8s-dist-k12-scope.md`, "K12b-29: global/local design", R2. A start-registered or start-allocated term is one
term for every machine, each of which has its own `HeapGS` (`heapAt G L`): it must not mention a `StoreCfg`, whose
field `S : ObjSpec` (`objAt`, the heap) differs between machines' local GS and makes the kernel compare heap terms. The
predicates the start shares read only the store's **key** (`StoreKey`): the codec's pure part, the two prefixes and
the history's ghost name `γh`, none of which mentions a heap. So each gets a key form here (`…K`, the same body over a
`StoreKey`), and the configuration form equals it at the configuration's key (`StoreCfg.key`, reducible) by `rfl`
(`…_key`): a machine converts at its own `HeapGS`, and the key form moves between machines' `HeapGS` by `.rfl`
(K12b-29's E2a). `StoreCfg` and `ObjSpec` do not change, nor any definition the specs are written in.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Calls
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreNodeShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.StoreOnlyDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI

/-- **A store's key**: the parts of its configuration (`StoreCfg`) the shared predicates read, none of which mentions a
heap: the codec's pure part (`ObjSpec`'s `ObjCodec`), the two prefixes and the caller's history name `γh`. -/
structure StoreKey (Obj : Type) where
  C : ObjCodec Obj
  pathPrefix : GoString
  resourcePrefix : GoString
  γh : GName

/-- The key's prefix (`StoreCfg.pfx`). -/
def StoreKey.pfx {Obj : Type} (k : StoreKey Obj) : GoString := k.pathPrefix ++ k.resourcePrefix

/-- The model state of etcd's state for the key `k` (`StoreCfg.abs`). -/
def StoreKey.abs {Obj : Type} [DecidableEq Obj] (k : StoreKey Obj) (σ : KVState) : KSt Obj :=
  absK k.C.dec k.pfx (linkv.absSt σ)

section key
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {Obj : Type} [DecidableEq Obj]

/-- **A configuration's key.** -/
@[reducible] def StoreCfg.key (c : StoreCfg GF Obj) : StoreKey Obj :=
  ⟨c.S.toObjCodec, c.pathPrefix, c.resourcePrefix, c.γh⟩

theorem StoreCfg.pfx_key (c : StoreCfg GF Obj) : c.pfx = c.key.pfx := rfl

theorem StoreCfg.abs_key (c : StoreCfg GF Obj) (σ : KVState) : c.abs σ = c.key.abs σ := rfl

/-- `versionAt`'s key form. -/
def versionAtK (k : StoreKey Obj) (key : GoString) (r : w64) (o : Obj) : IProp GF :=
  iprop(□ ∀ σ, kvSeen k.γh σ -∗ ⌜kubernetes.modAt key σ = r →
    ∃ b, (k.abs σ).items key = some ⟨o, uint.nat r, b⟩⌝)

instance versionAtK_persistent (k : StoreKey Obj) (key : GoString) (r : w64) (o : Obj) :
    Persistent (versionAtK (GF := GF) k key r o) := by
  unfold versionAtK; infer_instance

theorem versionAt_key [go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (c : StoreCfg GF Obj) (key : GoString) (r : w64) (o : Obj) :
    versionAt c key r o = versionAtK c.key key r o := rfl

/-- `kvWf`'s key form. -/
def kvWfK (k : StoreKey Obj) (σ : KVState) : Prop :=
  σ.kvs.Pairwise etcdKvLess ∧ KWf k.C.dec k.pfx (linkv.absSt σ)

/-- `kvWfHist`'s key form. -/
def kvWfHistK (k : StoreKey Obj) (σ : KVState) : Prop :=
  ∀ r, r ≤ σ.rev → ∀ v ∈ (σ.at r).kvs, (k.pfx <+: v.key → k.C.dec v.value ≠ none) ∧
    0 < uint.nat v.modRev ∧ uint.nat v.modRev ≤ r

theorem kvWf_key [go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] (c : StoreCfg GF Obj) (σ : KVState) :
    kvWf c σ = kvWfK c.key σ := rfl

theorem kvWfHist_key [go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] (c : StoreCfg GF Obj) (σ : KVState) :
    kvWfHist c σ = kvWfHistK c.key σ := rfl

end key

end k8s

namespace k8s_etcd3

open Iris Iris.BI k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section key
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `oneKeyRevs`'s key form. -/
def oneKeyRevsK (k : StoreKey DObj) (n : Nat) : IProp GF :=
  iprop(□ ∀ r : Nat, ⌜1 ≤ r ∧ r ≤ n⌝ → ∃ ch : Changes,
    ghostMapElem k.γh (W64 (r : Int)) DFrac.discard ch ∗
      ⌜((ch.map Prod.fst).filter (fun key => decide (k.pfx <+: key))).length ≤ 1⌝)

instance oneKeyRevsK_persistent (k : StoreKey DObj) (n : Nat) :
    Persistent (oneKeyRevsK (GF := GF) k n) := by
  unfold oneKeyRevsK; infer_instance

/-- `shistOwn`'s key form. -/
def shistOwnK (k : StoreKey DObj) (σ : KVState) : IProp GF :=
  iprop(histAuth k.γh σ ∗ oneKeyRevsK k σ.rev)

/-- `cachedObjOk`'s key form. -/
def cachedObjOkK (k : StoreKey DObj) (ob : Obj) : IProp GF :=
  iprop(⌜fitsD ob ∧ ob.ResourceVersion' ≠ W64 0 ∧ ob.Annotated' = false⌝ ∗
    □ ∀ key : GoString, ⌜k.pfx <+: key⌝ → versionAtK k key ob.ResourceVersion' (dobjOf ob))

instance cachedObjOkK_persistent (k : StoreKey DObj) (ob : Obj) :
    Persistent (cachedObjOkK (GF := GF) k ob) := by
  unfold cachedObjOkK; infer_instance

/-- `cachedIn`'s key form. -/
def cachedInK (k : StoreKey DObj) (x : Input) : IProp GF :=
  if x.UseCached' then cachedObjOkK k x.Cached' else iprop(True)

instance cachedInK_persistent (k : StoreKey DObj) (x : Input) :
    Persistent (cachedInK (GF := GF) k x) := by
  unfold cachedInK; split <;> infer_instance

/-- `kInOk`'s key form. -/
def kInOkK (k : StoreKey DObj) (f : w64) (i : GoInterface) : IProp GF :=
  iprop(∃ x, ⌜i = boxIn x ∧ GenInA x ∧ FloorOk f x⌝ ∗ cachedInK k x)

instance kInOkK_persistent (k : StoreKey DObj) (f : w64) (i : GoInterface) :
    Persistent (kInOkK (GF := GF) k f i) := by
  unfold kInOkK; infer_instance

variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem oneKeyRevs_key (c : StoreCfg GF DObj) (n : Nat) : oneKeyRevs c n = oneKeyRevsK c.key n := rfl

theorem shistOwn_key (c : StoreCfg GF DObj) (σ : KVState) : shistOwn c σ = shistOwnK c.key σ := rfl

theorem cachedObjOk_key (c : StoreCfg GF DObj) (ob : Obj) : cachedObjOk c ob = cachedObjOkK c.key ob := rfl

variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem cachedIn_key (c : StoreCfg GF DObj) (x : Input) : cachedIn c x = cachedInK c.key x := rfl

theorem kInOk_key [reg : EtcdGrove.k8s.CompactorRegistry] (c : StoreCfg GF DObj) (f : w64) (i : GoInterface) :
    kInOk c f i = kInOkK c.key f i := rfl

end key

end k8s_etcd3

namespace k8s_dist

open Iris Iris.BI k8s k8s_etcd3
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section key
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- `ansPost`'s key form. -/
def ansPostK (k : StoreKey DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (y : Output) (cp : Bool) :
    IProp GF :=
  iprop(⌜∀ s, (pMF g0 decOp).step s (boxIn x, boxOut y) = (pMF g0 decOp).step s (boxIn x, oc)⌝ ∗
    ⌜storeIoOk g0 x y⌝ ∗
    ⌜OutRevsBelow storeRevBound x y⌝ ∗
    ⌜x.Kind' = W64 5 → y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
    ⌜cp = true → pastReadPubL x = true ∨ pinnedReadL x = true⌝ ∗
    (⌜x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ []⌝ -∗ cachedObjOkK k (objOfL y)))

/-- `soFacts`'s key form. -/
def soFactsK (k : StoreKey DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) : IProp GF :=
  iprop(∃ y : Output, ⌜SOut.ofOut y o.Compacted = o⌝ ∗ ansPostK k g0 x oc y o.Compacted)

/-- `srvFacts`'s key form. -/
def srvFactsK (k : StoreKey DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) : IProp GF :=
  iprop(∃ y : Output, ⌜SOut.ofOut y o.Compacted = o⌝ ∗ ⌜x.Kind' ≠ W64 5 → y.WFailed' = false⌝ ∗
    ansPostK k g0 x oc y o.Compacted)

/-- `storeInOk`'s key form. -/
def storeInOkK (k : StoreKey DObj) (g0 : HSt) (x : Input) : IProp GF := kInOkK k g0.st.rv (boxIn x)

theorem ansPost_key (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (y : Output) (cp : Bool) :
    ansPost c g0 x oc y cp = ansPostK c.key g0 x oc y cp := rfl

theorem soFacts_key (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) :
    soFacts c g0 x oc o = soFactsK c.key g0 x oc o := rfl

theorem srvFacts_key (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) (oc : GoInterface) (o : SOut) :
    srvFacts c g0 x oc o = srvFactsK c.key g0 x oc o := rfl

theorem storeInOk_key (c : StoreCfg GF DObj) (g0 : HSt) (x : Input) :
    storeInOk c g0 x = storeInOkK c.key g0 x := rfl

end key

section kinv
/- `StoreInv`'s pending map counts `Input` by `k8s_etcd3.Input.countable`; `StoreWire` (imported here through
`StoreNodeShares`) declares another, `k8s_dist.Input.countable`, which the kernel can compare with it only by unfolding
both (a timeout): use `StoreInv`'s. -/
attribute [local instance high] k8s_etcd3.Input.countable
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `KOkD`'s key form (the same fields). -/
structure KOkDK (k : StoreKey DObj) (g0 : HSt) (S : linkv.PSet HSt Input) (σ : KVState)
    (M : GMap Nat Input) (nx : Nat) : Prop where
  closed : FClosed g0 S
  wf : kvWfK k σ
  hwf : kvWfHistK k σ
  keys : keysOkP σ
  vals : valsOkP σ
  fresh : ∀ n, nx ≤ n → M !! n = none
  ins : ∀ n i, M !! n = some i → InOk i ∧ isWriteL i = true ∧ i.Val'.length ≤ 2 ^ 20
  cfg : ∃ cf, S cf ∧ KRelH cf.st σ ∧ cf.st.hist.length = σ.rev ∧ (pendIns M).Perm cf.pend

/-- `kInvDW`'s key form. -/
def kInvDWK (γ : KNames) (k : StoreKey DObj) (g0 : HSt) (σ₀ σl : KVState) : IProp GF :=
  iprop(∃ (h : List OpV) (S : linkv.PSet HSt Input) (M : GMap Nat Input) (nx : Nat),
    ghostVar γ.h (1 : Qp).half h ∗ ghostMapAuth γ.p 1 M ∗ revOwnD γ σl ∗ shistOwnK k σl ∗
    ⌜etcd_dist.KVExt σ₀ σl ∧ run (pMF g0 decOp) (fInit g0) h = some S ∧ KOkDK k g0 S σl M nx⌝)

/-- `kInvDV`'s key form. -/
def kInvDVK (γ : KNames) (k : StoreKey DObj) (g0 : HSt) (γsh : GName) (σ₀ : KVState)
    (v : etcd_dist.PfxV) : IProp GF :=
  iprop(∃ σl : KVState, ⌜v = etcd_dist.pfxVH regP σl⌝ ∗ monoListLbOwn γsh σl.changes ∗ kInvDWK γ k g0 σ₀ σl)

/-- `kInvDBody`'s key form. -/
def kInvDBodyK (γ : KNames) (k : StoreKey DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState) : IProp GF :=
  iprop(∃ v, ghostVar γs (1 : Qp).half v ∗ kInvDVK γ k g0 γsh σ₀ v)

/-- `kInvD`'s key form. -/
def kInvDK (γ : KNames) (k : StoreKey DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState) : IProp GF :=
  iprop(inv drvDInvN (kInvDBodyK γ k g0 γs γsh σ₀) ∗ ⌜σ₀.rev + receiptBound GF ≤ 2 ^ 61⌝)

instance kInvDK_persistent (γ : KNames) (k : StoreKey DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState) :
    Persistent (kInvDK (GF := GF) γ k g0 γs γsh σ₀) := by
  unfold kInvDK; infer_instance

theorem KOkD_key (c : StoreCfg GF DObj) (g0 : HSt) (S : linkv.PSet HSt Input) (σ : KVState) (M : GMap Nat Input)
    (nx : Nat) : KOkD c g0 S σ M nx = KOkDK c.key g0 S σ M nx :=
  propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩⟩

theorem kInvDW_key (γ : KNames) (c : StoreCfg GF DObj) (g0 : HSt) (σ₀ σl : KVState) :
    kInvDW γ c g0 σ₀ σl = kInvDWK γ c.key g0 σ₀ σl := by
  unfold kInvDW kInvDWK
  simp only [KOkD_key, shistOwn_key]

theorem kInvDBody_key (γ : KNames) (c : StoreCfg GF DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState) :
    kInvDBody γ c g0 γs γsh σ₀ = kInvDBodyK γ c.key g0 γs γsh σ₀ := by
  unfold kInvDBody kInvDBodyK kInvDV kInvDVK
  simp only [kInvDW_key]

theorem kInvD_key (γ : KNames) (c : StoreCfg GF DObj) (g0 : HSt) (γs γsh : GName) (σ₀ : KVState) :
    kInvD γ c g0 γs γsh σ₀ = kInvDK γ c.key g0 γs γsh σ₀ := by
  unfold kInvD kInvDK
  rw [kInvDBody_key]

end kinv

section late
open Net
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- `lateOk`'s key form. -/
def lateOkK (k : StoreKey DObj) (γs γsh : GName) (σ₀ : KVState) (v : StoreLate) : IProp GF :=
  iprop(kInvDK v.γ k v.g0 γs γsh σ₀ ∗ pendCtxD v.γ v.γl v.γp v.g0 ∗ ⌜uint.nat v.g0.st.rv ≤ v.g0.hist.length⌝)

instance lateOkK_persistent (k : StoreKey DObj) (γs γsh : GName) (σ₀ : KVState) (v : StoreLate) :
    Persistent (lateOkK (hG := hG) k γs γsh σ₀ v) := by
  unfold lateOkK; infer_instance

/-- `storeUpdLate`'s key form: the store service's slot update as the start registers it. -/
def storeUpdLateK (k : StoreKey DObj) (γs γsh : GName) (σ₀ : KVState) (x : Input) (Φ : SOut → IProp GF) :
    IProp GF :=
  iprop(∃ v : StoreLate, □ lateOkK k γs γsh σ₀ v ∗
    storeUpdD v.γ v.γl v.γp v.g0 (fun x o => iprop(∃ oc, srvFactsK k v.g0 x oc o)) (storeInOkK k v.g0)
      (srvFactsK k v.g0) x Φ)

theorem lateOk_key (c : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) (v : StoreLate) :
    lateOk c γs γsh σ₀ v = lateOkK c.key γs γsh σ₀ v := by
  unfold lateOk lateOkK
  rw [kInvD_key]

theorem storeUpdLate_key (c : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) :
    storeUpdLate c γs γsh σ₀ = storeUpdLateK c.key γs γsh σ₀ := by
  funext x Φ
  unfold storeUpdLate storeUpdLateK
  simp only [lateOk_key]
  rfl

end late

section svcG
open github_com.mit_pdos.etcd_grove.examples.lib.remote
variable [GooseExts] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- **The store service, its global part** (K12b-29's E5): `storeSvc`'s bytes and update `upd`, values `True` (a
service's protocols read its bytes and update only: `svcAddr_storeSvcLate`). What the start registers, with
`upd := storeUpdLateK kS …`. -/
def storeSvcG (upd : Input → (SOut → IProp GF) → IProp GF) : RSvc GF Input SOut where
  ivAt _ _ := iprop(True)
  ovAt _ _ := iprop(True)
  ivAt_persistent _ _ := by infer_instance
  ovAt_persistent _ _ := by infer_instance
  ovRcv _ _ := iprop(True)
  ovRcv_persistent _ _ := by infer_instance
  encIn i := cap63 (inBytes i)
  encOut o := cap63 o.bytes
  encIn_len _ := cap63_len _
  encOut_len _ := cap63_len _
  unkAns _ _ := False
  encUnk _ := []
  encUnk_len _ := by simp
  upd := upd

end svcG

section svcAddr
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open Net
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- **The registered store service is the machine's late service**: `svcAddr` at the global part with the key's
update is the machine's at its configuration `c0` (whose key is `c0.key`). -/
theorem svcAddr_storeSvcLate [π : NetProtoGS] [ρ : RemoteGS] (c0 : StoreCfg GF DObj) (γs γsh : GName)
    (σ₀ : KVState) (a : GoString) :
    svcAddr (Gg := hG.goose_globalGS) (storeSvcG (storeUpdLateK c0.key γs γsh σ₀)) a =
      svcAddr (Gg := hG.goose_globalGS) (storeSvcLate c0 γs γsh σ₀).toRSvc a := by
  show _ = svcAddr (Gg := hG.goose_globalGS) (storeSvc (storeUpdLate c0 γs γsh σ₀)).toRSvc a
  rw [storeUpdLate_key]; rfl

end svcAddr

end k8s_dist
end EtcdGrove
end Perennial
