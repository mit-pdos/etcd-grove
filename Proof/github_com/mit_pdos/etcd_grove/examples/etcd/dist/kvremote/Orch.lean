/- Lean-first (no Rocq counterpart).

The proof of `Orch.spec`: `remote.Run` at the store `kvR kvAll (kvSys γk) kvEop` and the family
`txnFam` (porcupine's model `linkvtxnS L` for each table `L`: `Model()`'s `isModel`, `isModel_of_step`),
the orchestrator's global share converted (`kvRG`/`txnFamG` are `kvR`/`txnFam` to `remoteAddr`,
`pendCtx`, `pendLib`: `remoteAddr_kvRG`, `pendCtx_kvRG`, `pendLib_txnFamG`), with `Codec()` (`codecOk`), txnlin's `Gen` (its inputs
`GenIn`, so each is `iv` of a `VIn`), `ops` and `Attempt`; `Run`'s premises: the masks (`kvEop`,
`pendN`, `lintestN`: distinct names under `nroot`), `kvPendDec` (decodings `kvDec`), `kvR_hinj`, the store's state
timeless (`kvR_timeless`), the bounds (`kvOrchPre`), and `context`'s `isClosedchanInit` from the
program's initialization.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Orch
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Codec
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Model
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Gen
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Run
public import Perennial.Proof.context.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open EtcdGrove EtcdGrove.etcd_txnlin
open go_etcd_io.etcd.server.v3.etcdserver mvcc
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open Classical

/-! ## Masks -/

theorem pendN_kvEop : (↑pendN : CoPset) ⊆ ⊤ \ kvEop := by
  intro p hp
  have h1 := nclose_subseteq (nroot.@"remote") "pend" p hp
  simp only [kvEop, CoPset.in_diff, CoPset.in_union, not_or]
  refine ⟨CoPset.mem_full, ?_, ?_⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "remote" ≠ "raft_commit" by decide) p ⟨h1, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "remote" ≠ "server_kv" by decide) p ⟨h1, h⟩

theorem lintestN_kvEop : (↑lintest.lintestN : CoPset) ⊆ ⊤ \ (kvEop ∪ ↑pendN) := by
  intro p hp
  change p ∈ (↑(nroot.@"lintest") : CoPset) at hp
  simp only [kvEop, CoPset.in_diff, CoPset.in_union, not_or]
  refine ⟨CoPset.mem_full, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "raft_commit" by decide) p ⟨hp, h⟩
  · intro h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "server_kv" by decide) p ⟨hp, h⟩
  · intro h
    have h1 := nclose_subseteq (nroot.@"remote") "pend" p h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "remote" by decide) p ⟨hp, h1⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

theorem Orch.wp_proofS
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_Run : github_com.mit_pdos.etcd_grove.examples.lib.remote.Run.spec (GF := GF) (hG := hG)
      (St := GSt) (I := VIn kvAll) (O := VOut)) :
    Orch.specS (GF := GF) (hG := hG) := by
  intro sys hT nodes ns ops tmo
  wp_start as ⟨#Hnodes, Hpre⟩
  iunfold kvOrchPreS at Hpre
  icases Hpre with ⟨%γ, %Hb, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave #Hpend := pendCtx_kvRG kvAll sys kvEop γ $$ Hpend
  ihave Hlib := pendLib_txnFamG γ $$ Hlib
  ihave #Hra := (BigSepL.bigSepL_mono (PROP := IProp GF) (l := ns)
    (fun {_ a} _ => remoteAddr_kvRG kvAll sys kvEop a)) $$ Hra
  obtain ⟨hrb, hlen, hops, hprod⟩ := Hb
  ihave #Hcc : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Hg0 : lintest.genSpec (GF := GF)
      (functions github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Gen []) genInOk $$ []
  · iapply wp_Gen
    iPkgInit
  wp_auto
  wp_apply wp_Model as %m ⟨%Hp, #Hall⟩
  obtain ⟨Hp, Hsc, Hs⟩ := Hp
  ihave #Hm : □ ∀ L, github_com.anishathalye.porcupine.isModel (linkvtxnS (GF := GF) L) m $$ []
  · imodintro
    iintro %L
    icases Hall $$ %L with ⟨#Hi, #Hst, #Heh⟩
    iapply github_com.anishathalye.porcupine.isModel_of_step
    iframe Hi Hst Heh
    isplitr
    · ipureintro; exact Hp
    ipureintro; exact ⟨Hsc, Hs⟩
  wp_apply (wp_Codec kvAll sys kvEop) as %cd #Hcd
  ihave #Hgen : lintest.genSpec (GF := GF)
      (functions github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Gen [])
      (fun x => iprop(∃ i, (kvR (GF := GF) kvAll sys kvEop).ivAt x i)) $$ []
  · iunfold lintest.genSpec at Hg0
    iunfold lintest.genSpec
    iintro %id
    imodintro
    iintro %Φ %hid HΦ
    iapply Hg0
    · ipureintro; exact hid
    inext
    iintro %x #Hx
    iapply HΦ
    imodintro
    iunfold genInOk at Hx
    icases Hx with ⟨%y, %xm, %hx, #Hy⟩
    iexists ⟨xm, hx.2, trivial⟩
    simp only [kvR]
    iexists y
    iframe Hy
    ipureintro; exact hx.1
  ihave %Hal := ownSlice_len _ _ _ $$ Hnodes
  have hlen' : sint.Z nodes.len = ns.length := by
    have := Hal.1; word
  wp_apply wp_Run (kvR kvAll sys kvEop) txnFam kvDec γ m nodes ns cd _ ops _ tmo pendN_kvEop
    lintestN_kvEop (kvPendDec kvAll sys kvEop) (kvR_hinj kvAll sys kvEop)
    (fun st => kvR_timeless kvAll sys kvEop st) hrb (by rw [hlen']; omega) hops
    (by rw [hlen']; exact hprod) (sint.nat ops * readTries) (Nat.le_refl _) $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    imodintro
    iintro %L
    have hS : (txnFam (GF := GF)).S L = linkvtxnS L := rfl
    rw [hS]
    ihave H := Hm $$ %(L : List (github_com.anishathalye.porcupine.OpV × (InM × OutM)))
    iexact H
  iintro %r %hr
  wp_auto
  iapply HΦ
  ipureintro
  exact hr.1

/-- `kvOrchPre` is `kvOrchPreS` at the cluster's KV state `kvSys γk`, for some `γk`. -/
theorem kvOrchPre_S (ns : List GoString) (ops : w64) :
    kvOrchPre (Gg := hG.goose_globalGS) (ρ := ρ) ns ops ⊣⊢
      ∃ γk : KVNames, kvOrchPreS (Gg := hG.goose_globalGS) (ρ := ρ) (kvSys γk) ns ops := by
  unfold kvOrchPre kvOrchPreS; exact .rfl

/-- `Orch.spec`: `Orch.specS` at the cluster's KV state `kvSys γk`. -/
theorem Orch.wp_proof
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_Run : github_com.mit_pdos.etcd_grove.examples.lib.remote.Run.spec (GF := GF) (hG := hG)
      (St := GSt) (I := VIn kvAll) (O := VOut)) :
    Orch.spec (GF := GF) (hG := hG) := by
  intro nodes ns ops tmo
  iintro %Φ ⟨#Hpkg, #Hnodes, Hpre⟩ HΦ
  icases (kvOrchPre_S ns ops).1 $$ Hpre with ⟨%γk, Hpre⟩
  iapply (Orch.wp_proofS wp_Model wp_Codec wp_Gen wp_Run (kvSys γk) (fun st => inferInstance)
    nodes ns ops tmo) $$ [Hpre] HΦ
  iframe #
  iframe

end proof

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
