/- Lean-first (no Rocq counterpart).

The proof of `cacheHistory` (`Spec/.../dist/client/cacheHistory.lean`): perclient's `History` at `2w` clients
over txnwork's family `txnFam`, lintest's `libState` the pending-writes invariant's (`pendLibH`), the mask
`EappH`, the counter clock at `cacheClockN`, the inputs `cacheGen(w)`'s (`cacheInOk`), the per-call resource
`cacheP` (handed out by `cacheCalls`) and result `cacheQ`. The closure `apply(id, in)`, as remote's `Run`'s
(`decApplySpecId`):

* a writer (`id < w`): its slot used by its model input (`pendH_attemptW`), its pool ticket turned into a
  receipt (`rd_skip`), then `remote.Do` at `nodes[id]` with kvremote's codec, whose choice is the pending-writes
  invariant's (`pendH_choice`, with lintest's update, its `▷` stripped by a later credit): an answer gives
  lintest's continuation at its decoding (`kvPendDec`'s `dOk_ok`) and the Put's fact (`okFact_put`), an unknown
  outcome the continuation at the failed decoding (`dOk_err`);
* a reader: a store reader borrowed from the pool with the thread's level-`1` token (`rd_borrow`, its `▷`
  stripped by a later credit), `cacheGet` with the level-`0` token, the reader given back (`rd_giveBack`); the
  continuation at the read's decoding (`txnDOk`: the input's `inOwn`, the output's `outOwn`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheHistory
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGen
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheGet
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.History
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.CounterClock
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Codec
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Do
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheGetDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote EtcdGrove.etcd_txnlin
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]

set_option maxHeartbeats 3200000 in
theorem cacheHistory.wp_proof
    (wp_History : perclient.History.spec (GF := GF) (hG := hG))
    (wp_cacheGen : cacheGen.spec (GF := GF) (hG := hG))
    (wp_CounterClock : lintest.CounterClock.spec (GF := GF) (hG := hG))
    (wp_cacheGet : cacheGet.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Do : ∀ [π : NetProtoGS] [ρ : RemoteGS],
      Do.spec (GF := GF) (hG := hG) (St := GSt) (I := VIn cacheG) (O := VOut)) :
    cacheHistory.spec (GF := GF) (hG := hG) := by
  intro π ρ c cf γr γd cap nodes ns nops γkm γ γp N hpfx hAs hrb htb h63 h0 h60
  wp_start as ⟨Hlt0, #Hnodes, #Hcf, #Hpool, #Hpend, Hlib, #Hlb, #Hslots, #Hmap, Hns, Htoks⟩
  ihave #Plt : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest $$ []
  · iPkgInit
  ihave #Ppc : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient $$ []
  · iPkgInit
  ihave #Prem : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Pkvr : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote $$ []
  · iPkgInit
  ihave %Hnl := ownSlice_len $$ Hnodes
  have hnl : sint.Z nodes.len = ns.length := by have := Hnl.1; word
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hns with ⟨#Hra, Hbud⟩
  ihave Hcalls := cacheCalls γ γp ns (sint.nat nops) $$ [Htoks Hbud]
  · iframe Htoks Hbud
  wp_auto
  ipersist c
  ipersist nodes
  ipersist w
  ipersist nops
  have hnn : sint.nat nodes.len = ns.length := by
    have := Hnl.1; omega
  wp_apply (wp_cacheGen nodes.len (by word)) as %gen #Hgen
  rw [hnn] at *
  wp_apply (wp_CounterClock cacheClockN hrb) as %clock ⟨%clockVal, #Hclock, Ht0⟩
  (try wp_auto)
  have hcl : sint.Z (W64 2 * nodes.len) = 2 * ns.length := by
    have := Hnl.2; rw [← hnl]; word
  have hcn : sint.nat (W64 2 * nodes.len) = 2 * ns.length := by
    have := hcl; word
  have hS := kvPendDec (GF := GF) cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop
  wp_apply (wp_History _ txnFam _ gen clock (cacheInOk (GF := GF) ns.length)
      (fun id i o => cacheQ γkm γ γp ns.length id i o) (pendLibH γ) (cacheP γ γp ns (sint.nat nops))
      clockVal (W64 0) EappH ↑cacheClockN (W64 2 * nodes.len) nops true) $$ [Hlib Ht0 Hcalls Hlt0]
    as %sl %hs ⟨%L, Hsl, Hcap, #Hio, #Hin, HQ, Hlt0, %Hh⟩
  · isplitr
    · iunfold perclient.decApplySpecId
      iintro %id %i
      imodintro
      iintro %Φ' ⟨%Hid, Hin, Htt, HP⟩ HAU
      iunfold cacheInOk at Hin
      icases Hin with ⟨%x0, %m, %Hm, #Hx⟩
      obtain ⟨rfl, hgen, hsel⟩ := Hm
      ihave %Hxf : ⌜x0.Kind' = m.kind ∧ x0.Key' = m.key ∧ x0.Val' = m.val⌝ $$ [Hx]
      · iunfold inOwn at Hx
        icases Hx with ⟨%h, -⟩
        ipureintro; exact ⟨h.1, h.2.1, h.2.2.1⟩
      wp_auto_lc 2
      iunfold cacheP at HP
      icases HP with ⟨%j, %Hj, Hst, Htk, Hb⟩
      have hid0 : (sint.nat id : Int) = sint.Z id := by have := Hid.1; word
      wp_if_destruct
      · -- a writer: a Put through its machine
        have hidw : sint.Z id < (ns.length : Int) := by rw [← hnl]; exact Hif
        rw [ite_cond_eq_true _ _ (eq_true hidw)] at hsel
        have hnat : sint.nat id < ns.length := by omega
        obtain ⟨a, ha⟩ : ∃ a, ns[sint.nat id]? = some a := ⟨_, List.getElem?_eq_getElem hnat⟩
        ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun _ a =>
          remoteAddr (Gg := hG.goose_globalGS) (cacheR (GF := GF) γkm) a) ha $$ Hra
        have hga : ns.getD (sint.nat id) default = a := by
          simp only [List.getD_eq_getElem?_getD, ha]; rfl
        simp only [hnat, ↓reduceIte, hga]
        imod pendH_attemptW γ _ (sint.nat id) j m ⊤ (fun _ _ => CoPset.mem_full) $$ Hslots Hst
          with ⟨Hused, #Hatt⟩
        imod rd_skip γp _ N _ (sint.nat id, j) ⊤ (fun _ _ => CoPset.mem_full) $$ Hpool Htk with Hdone
        rw [ite_cond_eq_true _ _ (eq_true (⟨Hid.1, Hif⟩ : 0 ≤ sint.Z id ∧ sint.Z id < sint.Z nodes.len))]
        wp_apply wp_load_slice_index nodes (sint.Z id) ns DFrac.discard a Hid.1 $$ [Hnodes] as -
        · iframe Hnodes; ipureintro
          rw [show (sint.Z id).toNat = sint.nat id from rfl]; exact ha
        (try wp_auto)
        wp_apply (wp_Codec cacheG (kvSysT γkm.kv (cacheT γkm.ch)) kvEop) as %cd #Hcd
        (try wp_auto)
        let xv : VIn cacheG := ⟨m, hgen, hsel⟩
        let K : DH → IProp GF := fun dd => iprop(∀ o',
          ((txnFam (GF := GF)).dOk (boxIn x0) o' dd ∗
            cacheQ γkm γ γp ns.length id (boxIn x0) o' ∗ perclient.applyTok) -∗ Φ' #o')
        ihave Hch := pendH_choice γkm γ xv K $$ Hpend Hatt Hlc1 [HAU]
        · inext
          iapply linAUH_of_au
          simp only [K]
          iexact HAU
        ihave #Hiv : (cacheR (GF := GF) γkm).ivAt (boxIn x0) xv $$ []
        · simp only [cacheR, kvR]
          iexists x0
          iframe Hx
          ipureintro; rfl
        wp_apply (wp_Do (cacheR (GF := GF) γkm) a (boxIn x0) xv
            (fun o => iprop(K (kvDec xv (.ok o)) ∗ putFact γkm xv.1 o.1)) (K (kvDec xv .err)) cd
            (W64 10000000000)) $$ [Hch Hb] as %rv Hv
        · iframe #
          iframe Hb
          isplitr
          · rw [show (cacheR (GF := GF) γkm).B.isWrite ((cacheR (GF := GF) γkm).mi xv) = true
              from cacheG_write xv]
            simp only [↓reduceIte]; itrivial
          iexact Hch
        icases Hv with (⟨%o, #Hvo, HK, #Hfact⟩ | ⟨#Hvu, HK⟩)
        · (try wp_auto)
          iapply HK
          iframe Htt
          isplitr
          · iapply (hS.dOk_ok (boxIn x0) rv xv o)
            isplit
            · iexact Hiv
            · rw [cacheR_ovRcv]; iexact Hvo
          iunfold cacheQ
          iexists j, x0, m
          iframe Hused Hdone
          isplitr
          · ipureintro; exact ⟨rfl, Hxf⟩
          imodintro
          iapply okFact_put γkm ns.length id x0 m hsel rv o.1
          iframe Hx Hfact
          iexact Hvo
        · (try wp_auto)
          iapply HK
          iframe Htt
          isplitr
          · iapply (hS.dOk_err (boxIn x0) rv xv)
            isplit
            · iexact Hiv
            · rw [cacheR_unkRcv]; iexact Hvu
          iunfold cacheQ
          iexists j, x0, m
          iframe Hused Hdone
          isplitr
          · ipureintro; exact ⟨rfl, Hxf⟩
          imodintro
          ihave #Hpf : putFact (GF := GF) γkm m errM $$ []
          · unfold putFact
            rw [if_neg (by simp [errM, zOut])]
            itrivial
          iapply okFact_put γkm ns.length id x0 m hsel rv errM
          iframe Hx Hpf
          iexact Hvu
      · -- a reader: a get through the cache, with a store reader from the pool
        have hidw : ¬ sint.Z id < (ns.length : Int) := by rw [← hnl]; exact Hif
        rw [ite_cond_eq_false _ _ (eq_false hidw)] at hsel
        obtain ⟨k, rfl⟩ := hsel
        have hk : k ∈ wksL := cacheRange_key hgen
        iclear Hb
        iunfold perclient.applyTok at Htt
        icases Htt with ⟨Hl0, Hl1⟩
        imod rd_borrow γp _ N _ (sint.nat id, j) ⊤ (fun _ _ => CoPset.mem_full) $$ Hpool Htk Hl1
          with ⟨HR, Hloan⟩
        imod (lc_fupd_elim_later (E := ⊤) (P := cacheReader (EM := client.etcdModelOfKV γkm) cf))
          $$ Hlc1 HR with HR
        (try wp_auto)
        let K : DH → IProp GF := fun dd => iprop(∀ o',
          ((txnFam (GF := GF)).dOk (boxIn x0) o' dd ∗
            cacheQ γkm γ γp ns.length id (boxIn x0) o' ∗ perclient.applyTok) -∗ Φ' #o')
        have hkey : x0.Key' = k := Hxf.2.1
        rw [hkey]
        iapply wp_fupd
        wp_apply (wp_cacheGet c cf γr γd cap γkm γ _ (sint.nat id) j k K hk (hpfx k hk) hAs)
          $$ [Hl0 HR Hst HAU] as %y ⟨Hl0, HR, ⟨%ym, HK, #Hy⟩, Hused⟩
        · iframe #
          iframe Hl0 HR Hst
          inext
          iapply linAUH_of_au
          simp only [K]
          iexact HAU
        imod rd_giveBack γp _ N _ (sint.nat id, j) ⊤ (fun _ _ => CoPset.mem_full) $$ Hpool Hloan HR
          with ⟨Hl1, Hdone⟩
        (try wp_auto)
        imodintro
        iapply HK
        isplitr
        · simp only [txnFam, txnDOk]
          iexists x0, y, ym
          iframe Hx Hy
          ipureintro
          exact ⟨rfl, rfl, rfl, hgen.1.2.2.2.2.2.1⟩
        isplitl [Hused Hdone]
        · iunfold cacheQ
          iexists j, x0, cacheRangeM k
          iframe Hused Hdone
          isplitr
          · ipureintro; exact ⟨rfl, Hxf⟩
          imodintro
          iapply okFact_reader γkm ns.length id _ _ hidw
        iunfold perclient.applyTok
        iframe Hl0 Hl1
    isplitl []
    · iexact Hgen
    isplitl []
    · iexact Hclock
    isplitl [Hlib]
    · rw [show (txnFam (GF := GF)).M.init = tSeq.init from rfl]
      iexact Hlib
    isplitl [Ht0]
    · iexact Ht0
    rw [hcn]
    isplitl [Hcalls]
    · iexact Hcalls
    isplitl [Hlt0]
    · simp only [perclient.addBudget, ↓reduceIte]
      iframe Hlt0
      ipureintro; exact htb
    ipureintro
    refine ⟨lintestN_EappH, lintestN_cacheClock, by rw [hcl]; omega, h0, ?_⟩
    rw [hcl]; exact h60
  ihave %Hin' := bigSepL_inOk ns.length hs $$ Hin
  ihave Hlt0 : (levelTok 0 : IProp GF) $$ [Hlt0]
  · simp only [perclient.addBudgetBack, ↓reduceIte]
    iexact Hlt0
  iapply HΦ
  iexists L
  iframe Hsl Hcap Hio HQ Hlt0
  ipureintro
  obtain ⟨hh, hlin, hlen, hcid⟩ := Hh
  refine ⟨hh, hlin, by rw [hlen, hcl], fun o ho => ⟨(hcid o ho).1, by have := (hcid o ho).2; rw [hcl] at this; exact this, Hin' o ho⟩⟩

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
