/-
The proof of `Spec/.../mvcc/hashStorage__Hashes.lean` (#99, 2026-12-19): `hashMu` read-locked by a
slot borrowed from the hash storage's pool with the caller's level-0 token (as `HashByRev`), the
stored slice (`hashesR`, at the reader's fraction) appended to a fresh empty slice of its length,
`hashMu` released and the slot given back; the copy's entries keep the stored certificates
(`hashCache`, persistent).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.hashStorage__Hashes
public import Perennial.Proof.sync.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

theorem mvcc.hashStorage.Hashes.wp_proof :
    mvcc.hashStorage.Hashes.spec (GF := GF) (hG := hG) := by
  intro _ hp a
  wp_start as ⟨#Hok, Htk0⟩
  ihave #Hok' := Hok
  iunfold mvcc.hashStorageOk at Hok'
  icases Hok' with ⟨%lg, -, -, -, Hpool⟩
  ihave Hpl := Hpool $$ %(ThreadBoundLe.le (GF := GF) (2 ^ 30))
  icases Hpl with ⟨%γp, #Hpl⟩
  wp_auto_lc 1
  -- a reader slot of `hashMu` from the pool, for the level-0 token
  imod threadPool.borrowL_lc mvcc.hashPoolN 0 γp _ ⊤ CoPset.subseteq_top $$ [$Hlc1 $Hpl $Htk0]
    with ⟨Hhm, Hln⟩
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$Hhm] as ⟨Hhl, HP⟩
  wp_auto_lc 2
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.hashesR hp a sync.rfrac)) $$ Hlc2 HP with HP
  iunfold mvcc.hashesR at HP
  icases HP with ⟨%sl, %xs, Hf, Hsl, Hcap, #Hcache, %Hlen⟩
  wp_auto
  ihave %Hwf := ownSlice_wf $$ Hsl
  wp_apply (wp_slice_make3 (V := KeyValueHash) (W64 0) sl.len ⟨by word, Hwf.1⟩)
    as %bs ⟨Hbs, Hbcap, -⟩
  (try wp_auto)
  wp_apply wp_slice_append $$ [$Hbs $Hbcap $Hsl] as %s1 ⟨Hs1, -, Hsl⟩
  (try wp_auto)
  wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hhl Hf Hsl Hcap] as Hhm
  · inext
    iunfold mvcc.hashesR
    iexists sl, xs
    iframe Hcache
    iframe
    ipureintro; exact Hlen
  imod threadPool.giveBackL mvcc.hashPoolN 0 γp _ ⊤ CoPset.subseteq_top $$ [$Hpl $Hln $Hhm]
    with Htk0
  (try wp_auto)
  iapply HΦ
  iframe Htk0
  iexists _
  iframe Hs1
  have hx : List.replicate 0 (zero_val KeyValueHash) ++ xs = xs := by
    simp
  rw [hx]
  iexact Hcache

end proof

end EtcdGrove
end Perennial
