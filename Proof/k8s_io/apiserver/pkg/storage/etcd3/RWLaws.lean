/-
Lean-first (no Rocq counterpart).

# The store's writes that may decline, over any update family (k8s-dist K8-20)

`Delete` and `GuaranteedUpdate` (and their callees `conditionalDelete`, `deleteOnce`, `updateOnce`) take the
caller's update at each member as an abstract persistent `U γv` (in process `k8sAuRW`; on the shared KV
`k8s_dist.k8sAuRWD`), given two laws of it (`RWLaws`):
- **the read** (`rwHandAu`): a persistent update at `rwMask` (the store fires it inside its own invariant,
  `rwInv` at `k8sN`) that keeps etcd's state, telling the store its facts there (`rdFacts`) after the firing,
  and, when the store hands the caller's token `W` at the firing (`b = true`: the first read's state with the
  response's pair, where the step is the identity), answering the caller's `Φ σ`. It cannot be a one-shot
  update given `W` beforehand: the store fires it inside a read's firing, which may abort, and an aborted
  one-shot update does not give `W` back.
- **the conditional transaction** (`k8sAuRW_kvAu1`'s statement): at the store's `OptimisticDelete` or
  `OptimisticPut` of the key (`RWOp`), with `W`, the client's one-shot update of etcd there.

`k8sAuRW_hand`, `k8sAuRW_laws`: `k8sAuRW` meets them. `rwInv_readAuG`/`rwInv_makerG`: `FirstRead`'s
`rwInv_readAu`/`rwInv_maker` over `rwHandAu`; `rwLaws_kvAus`: `k8sAusRW_kvAu1` over the law.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.FirstRead

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable {Obj : Type} [DecidableEq Obj]

/-- **The read law's update** (see the file header). -/
def rwHandAu (γk : KVNames) (c : StoreCfg GF Obj) (step : KSt Obj → KSt Obj) (W : IProp GF)
    (Φ : KVState → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ rwMask, ∅
    <{ ∀∀ (b : Bool), etcdKV γk σ ∗ ⌜kvRoom σ⌝ ∗
        (if b then W ∗ ⌜kvWf c σ → step (c.abs σ) = c.abs σ⌝ else iprop(True)),
      COMM rdFacts c σ ∗ (if b then Φ σ else iprop(True)) }>)

instance rwHandAu_persistent (γk : KVNames) (c : StoreCfg GF Obj) (step : KSt Obj → KSt Obj)
    (W : IProp GF) (Φ : KVState → IProp GF) : Persistent (rwHandAu γk c step W Φ) := by
  unfold rwHandAu; infer_instance

/-- **The store's conditional transactions on `key`**: `OptimisticDelete` or `OptimisticPut` at a
revision. -/
def RWOp (key : GoString) (op : KVOp) : Prop :=
  (∃ rev, op = .txn (kubernetes.optDelTxn key rev true)) ∨
    (∃ v rev, op = .txn (kubernetes.optPutTxn key v rev true))

/-- What `k8sAuRW_kvAu1` asks of a conditional transaction (see there). -/
def RWStepOk (c : StoreCfg GF Obj) (step : KSt Obj → KSt Obj) (op : KVOp) (ok hand : KVState → Bool)
    (A : KVState → Prop) : Prop :=
  (∀ σ, kvWf c σ → σ.rev + 2 < 2 ^ 63 → A σ →
    (ok σ = true → kvWf c (kvOpStep op σ) ∧ c.abs (kvOpStep op σ) = step (c.abs σ)) ∧
    (ok σ = false → kvOpStep op σ = σ ∧ (hand σ = true → step (c.abs σ) = c.abs σ))) ∧
  (∀ σ, kvWf c σ → KeysIn c.pfx σ (kvOpStep op σ)) ∧ (∀ σ, kvWf c σ → KvOne σ (kvOpStep op σ))

/-- **The laws the store needs of the caller's updates `U`** (see the file header). -/
def RWLaws (c : StoreCfg GF Obj) (key : GoString) (step : KSt Obj → KSt Obj) (W : IProp GF)
    (Φ : KVState → IProp GF) (U : KVNames → IProp GF) : Prop :=
  (∀ γv, γv ∈ c.K.kvs → U γv ⊢ rwHandAu γv c step W Φ) ∧
  (∀ γv, γv ∈ c.K.kvs → ∀ (op : KVOp) (ok hand : KVState → Bool) (A : KVState → Prop),
    RWOp key op → RWStepOk c step op ok hand A →
    U γv ∗ W ∗ □ (∀ σ, kvSeen c.γh σ -∗ ⌜A σ⌝) ⊢
      kvOpAu1 γv op (fun σ => iprop((if ok σ || hand σ then Φ σ else W) ∗ rdFacts c σ ∗ ⌜A σ⌝)))

/-- **`k8sAuRW` gives the read law** (`b = false`: a plain read; `b = true`: the linearization
point at a state where the step is the identity). -/
theorem k8sAuRW_hand (γk : KVNames) (c : StoreCfg GF Obj) (step : KSt Obj → KSt Obj)
    (W : IProp GF) (Φ : KVState → IProp GF) :
    k8sAuRW γk c step W Φ ⊢ rwHandAu γk c step W Φ := by
  have h : k8sAuRW γk c step W Φ ⊢ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ rwMask, ∅
      <{ ∀∀ (b : Bool), etcdKV γk σ ∗ ⌜kvRoom σ⌝ ∗
        (if b then W ∗ ⌜kvWf c σ → step (c.abs σ) = c.abs σ⌝ else iprop(True)),
      COMM rdFacts c σ ∗ (if b then Φ σ else iprop(True)) }> := by
    refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
    iintro ⟨-, #HAU0⟩
    ihave #HAU := HAU0
    iunfold k8sAuRW at HAU
    ihave HAC := aupd_aacc $$ HAU
    iunfold atomic_acc at HAC
    unfold atomic_acc
    imod HAC with HAC
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HAC
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    icases HAC with ⟨%σ, ⟨Hkv, %Hwf, #Hseen⟩, Hcl⟩
    imodintro
    iexists σ
    iframe Hkv
    isplit
    · iintro Hkv
      icases Hcl with ⟨Habort, -⟩
      imod Habort $$ [Hkv] with -
      · iframe Hkv Hseen
        ipureintro; exact Hwf
      imodintro
      iframe HAU0
    · icases Hcl with ⟨-, Hcommit⟩
      iintro %b ⟨Hkv, %Hroom, Hb⟩
      have hr : σ.rev + 2 < 2 ^ 63 := by unfold kvRoom at Hroom; omega
      cases b
      · ispecialize Hcommit $$ %false %σ
        isimp only [Bool.false_eq_true, ↓reduceIte] at Hcommit
        imod Hcommit $$ [Hkv] with -
        · iframe Hkv
          ipureintro; exact ⟨Hroom, trivial⟩
        imodintro
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold rdFacts
        iframe Hseen
        ipureintro; exact ⟨Hwf, hr⟩
      · isimp only [↓reduceIte] at Hb
        icases Hb with ⟨HW, %Hid⟩
        ispecialize Hcommit $$ %true %σ
        isimp only [↓reduceIte] at Hcommit
        imod Hcommit $$ [Hkv HW] with HΦ
        · iframe Hkv HW
          ipureintro; exact ⟨Hroom, Hwf, (Hid Hwf).symm, Or.inl rfl, keysIn_refl _ _⟩
        imodintro
        simp only [↓reduceIte]
        iframe HΦ
        unfold rdFacts
        iframe Hseen
        ipureintro; exact ⟨Hwf, hr⟩
  unfold rwHandAu
  iintro #H
  imodintro
  iapply h
  iexact H

/-- **`k8sAuRW` meets the laws** (`k8sAuRW_hand`, `k8sAuRW_kvAu1`). -/
theorem k8sAuRW_laws (c : StoreCfg GF Obj) (key : GoString) (step : KSt Obj → KSt Obj)
    (W : IProp GF) (Φ : KVState → IProp GF) :
    RWLaws c key step W Φ (fun γv => k8sAuRW γv c step W Φ) := by
  refine ⟨fun γv _ => k8sAuRW_hand γv c step W Φ, ?_⟩
  intro γv _ op ok hand A hop ⟨h, hk, hone⟩
  have hkv : op.isKV := by
    rcases hop with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  exact k8sAuRW_kvAu1 γv c step W Φ op hkv ok hand A h hk hone

/-- **`k8sAusRW_kvAu1` over the laws.** -/
theorem rwLaws_kvAus (c : StoreCfg GF Obj) (key : GoString) (step : KSt Obj → KSt Obj)
    (W : IProp GF) (Φ : KVState → IProp GF) (U : KVNames → IProp GF) [∀ γv, Persistent (U γv)]
    (hU : RWLaws c key step W Φ U) (op : KVOp) (hop : RWOp key op) (ok hand : KVState → Bool)
    (A : KVState → Prop) (hst : RWStepOk c step op ok hand A) :
    (W ∗ □ (∀ σ, kvSeen c.γh σ -∗ ⌜A σ⌝)) ∗ ([∗list] x ∈ c.K.kvs, U x) ⊢
      [∧list] x ∈ c.K.kvs, kvOpAu1 x op (fun σ => iprop((if ok σ || hand σ then Φ σ else W) ∗
        rdFacts c σ ∗ ⌜A σ⌝)) := by
  apply client.bigAndL_of_sep c.K.kvs _ U
  intro x hx
  iintro ⟨⟨HW, #HA⟩, #Hx⟩
  iapply hU.2 x hx op ok hand A hop hst
  iframe Hx HW HA

/-- **`rwInv_readAu` over the read law.** -/
theorem rwInv_readAuG (γk : KVNames) (γc γt γp : GName) (c : StoreCfg GF Obj) (key : GoString)
    (step : KSt Obj → KSt Obj) (hand : KVState → Bool) (hok : HandOk c key step hand)
    (W : IProp GF) [Timeless W] (Φ : KVState → IProp GF) (R m : w64) :
    rwInv γc γt γp c key hand W Φ ∗ dghostVar γp DFrac.discard (some (R, m)) ∗
      rwHandAu γk c step W Φ ⊢ kvReadAu γk (rdQ γc γp c key hand R m) := by
  -- `icases` on the invariant's `▷ ∃ σ, …` needs an inhabitant of `KVState` (`intoExists_later`)
  haveI : Inhabited KVState := ⟨{ compacted := 0, base := ∅, changes := [] }⟩
  have h : rwInv γc γt γp c key hand W Φ ∗ dghostVar γp DFrac.discard (some (R, m)) ∗
      rwHandAu γk c step W Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk ((fun σ => σ) σ) ∗ ⌜kvRoom σ⌝, COMM □ rdQ γc γp c key hand R m σ }> := by
    have Hm := k8sN_mask
    refine (BI.and_intro BI.true_intro .rfl).trans (aupd_intro ?_)
    iintro ⟨-, #Hc, #Hp, #HAU⟩
    unfold atomic_acc
    ihave #Hc' := Hc
    iunfold rwInv at Hc'
    iinv Hc' with Hi Hclose
    ihave #HAUk := HAU
    iunfold rwHandAu at HAUk
    ihave HAC := aupd_aacc $$ HAUk
    iunfold atomic_acc at HAC
    imod HAC with HAC
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HAC
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    icases HAC with ⟨%σ, Hkv, Hcl⟩
    imodintro
    iexists σ
    iframe Hkv
    isplit
    · -- abort: nothing moved
      iintro Hkv
      icases Hcl with ⟨Habort, -⟩
      imod Habort $$ Hkv with -
      imod Hclose $$ Hi with -
      imodintro
      iframe Hc Hp HAU
    · iintro ⟨Hkv, %Hroom⟩
      icases Hcl with ⟨-, Hcommit⟩
      by_cases hm : rdPair key σ = (R, m) ∧ hand σ = true
      · iunfold rwBody at Hi
        icases Hi with (⟨>HW, >Hγc⟩ | ⟨%σ1, %R', %m', >#Hv1, >#Hp', >%Hf, >#Hf1, Hrest⟩ |
          ⟨%σ', %R', %m', >Ht', >#Hp', >%Hf, >#Hf'⟩)
        · -- the token is there: handed here
          ispecialize Hcommit $$ %true
          isimp only [↓reduceIte] at Hcommit
          imod Hcommit $$ [Hkv HW] with ⟨#Hfs, HΦ⟩
          · iframe Hkv HW
            ipureintro; exact ⟨Hroom, fun hw => hok.id σ hw hm.2⟩
          imod dghostVar_update (some σ) γc none $$ Hγc with Hγc
          imod dghostVar_persist γc 1 _ $$ Hγc with #Hγc
          imod Hclose $$ [HΦ] with -
          · inext
            iunfold rwBody
            iright
            ileft
            iexists σ, R, m
            iframe Hγc Hp Hfs
            isplitr
            · ipureintro; exact hm
            ileft
            iexact HΦ
          imodintro
          imodintro
          iunfold rdQ
          iframe Hfs Hp
          iintro %_
          iexists σ
          iframe Hγc Hfs
          ipureintro; exact hm
        · -- already handed (at a state with the same pair)
          ispecialize Hcommit $$ %false
          isimp only [Bool.false_eq_true, ↓reduceIte] at Hcommit
          imod Hcommit $$ [Hkv] with ⟨#Hfs, -⟩
          · iframe Hkv; ipureintro; exact ⟨Hroom, trivial⟩
          ihave %Hpe := dghostVar_agree γp _ _ _ _ $$ Hp' Hp
          simp only [Option.some.injEq] at Hpe
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj Hpe
          imod Hclose $$ [Hrest] with -
          · inext
            iunfold rwBody
            iright
            ileft
            iexists σ1, R', m'
            iframe Hv1 Hp Hf1 Hrest
            ipureintro; exact Hf
          imodintro
          imodintro
          iunfold rdQ
          iframe Hfs Hp
          iintro %_
          iexists σ1
          iframe Hv1 Hf1
          ipureintro; exact Hf
        · -- taken back: the response's state does not hand, but it has this state's item
          ispecialize Hcommit $$ %false
          isimp only [Bool.false_eq_true, ↓reduceIte] at Hcommit
          imod Hcommit $$ [Hkv] with ⟨#Hfs, -⟩
          · iframe Hkv; ipureintro; exact ⟨Hroom, trivial⟩
          ihave %Hpe := dghostVar_agree γp _ _ _ _ $$ Hp' Hp
          simp only [Option.some.injEq] at Hpe
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj Hpe
          ihave %Hsame := rdPair_items c key σ' σ (Hf.1.trans hm.1.symm) $$ [Hf' Hfs]
          · iframe Hf' Hfs
          have := hok.loc σ' σ Hsame.1 Hsame.2
          rw [Hf.2, hm.2] at this
          cases this
      · -- not the response's pair, or no handing: a plain read
        ispecialize Hcommit $$ %false
        isimp only [Bool.false_eq_true, ↓reduceIte] at Hcommit
        imod Hcommit $$ [Hkv] with ⟨#Hfs, -⟩
        · iframe Hkv; ipureintro; exact ⟨Hroom, trivial⟩
        imod Hclose $$ Hi with -
        imodintro
        imodintro
        iunfold rdQ
        iframe Hfs Hp
        iintro %hm'
        exact absurd hm' hm
  unfold kvReadAu kvAu
  iintro #H
  imodintro
  ihave H2 := h $$ H
  iexact H2

/-- **`rwInv_maker` over the read law.** -/
theorem rwInv_makerG (γc γt γp : GName) (c : StoreCfg GF Obj) (key : GoString)
    (step : KSt Obj → KSt Obj) (hand : KVState → Bool) (hok : HandOk c key step hand)
    (W : IProp GF) [Timeless W] (Φ : KVState → IProp GF) (U : KVNames → IProp GF)
    [∀ γv, Persistent (U γv)] (hU : ∀ γv, γv ∈ c.K.kvs → U γv ⊢ rwHandAu γv c step W Φ) :
    rwInv γc γt γp c key hand W Φ ∗ dghostVar γp (DFrac.own 1) (none : Option (w64 × w64)) ∗
      □ ([∗list] γv ∈ c.K.kvs, U γv) ⊢
      (iprop(∀ R m, |==> □ [∧list] γv ∈ c.K.kvs,
        ⌜rdQ γc γp c key hand R m = fun _ => iprop(True)⌝ ∨
          kvReadAu γv (rdQ γc γp c key hand R m)) : IProp GF) := by
  iintro ⟨#Hc, Hp, #Haus⟩ %R %m
  imod dghostVar_update (some (R, m)) γp none $$ Hp with Hp
  imod dghostVar_persist γp 1 _ $$ Hp with #Hp
  imodintro
  imodintro
  refine BigAndL.bigAndL_intro fun k x hk => ?_
  have hx : x ∈ c.K.kvs := List.mem_of_getElem? hk
  iintro ⟨⟨#Hc, #Haus⟩, #Hp⟩
  iright
  iapply rwInv_readAuG x γc γt γp c key step hand hok W Φ R m
  iframe Hc Hp
  iapply (hU x hx)
  iapply (BigSepL.bigSepL_mem (Φ := U) hx) $$ Haus

end defs

end k8s
end EtcdGrove
end Perennial
