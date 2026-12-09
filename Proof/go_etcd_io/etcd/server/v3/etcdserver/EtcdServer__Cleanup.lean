/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Cleanup.lean` (the restart plan's
R2b-3c part 2b, 2026-11-04). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Cleanup
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Stop
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.Cleanup.wp_proof
    (hLS : lease.lessor.Stop.spec (GF := GF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := GF)) (hsh : mvcc.api.shapes.law (GF := GF))
    (hBC : backend.backend.Close.spec (GF := GF) (hG := hG)) :
    EtcdServer.Cleanup.spec (GF := GF) (hG := hG) := by
  intro s lp kv γ q Pkm stl K γbe γlv d dq W Pk cp X Y tg
  haveI := Hp.1
  wp_start as ⟨#Hlf, Hstop, #Hkvf, #Hws, Hmo, Hrds, Hmb, #Hauf, #HaC, Htpa, Hbr, Hbe, Hγbe, Hlv, #Hb,
    #Hsc, Hopen, HX, #Hreq, #Hcpf, #Hcpok⟩
  (try wp_auto)
  -- `s.lessor.Stop()`
  ihave #Hlpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  wp_apply (hLS lp) $$ [$Hstop]
  (try wp_auto)
  -- `s.kv.Close()`
  ihave #Hmpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  -- `KV.Close.contract` at the handle's dynamic type (`shapes.law`); with every reader token and
  -- the backend's share, the caller's census gives the backend's whole open token (R2b-3d stage 5c;
  -- the reader tokens, 2026-11-06)
  ihave %Hsh := hsh.1 kv γ $$ Hws
  obtain ⟨kty, kvv, Hkveq, -, -, -, -, -, -, -, -, -, -, -, hClose⟩ := Hsh
  subst Hkveq
  simp only [interface.mkOk]
  (try wp_auto)
  wp_apply (hClose γ) $$ [$Hmo] as Hcl
  · iframe #
  (try wp_auto)
  -- `s.authStore.Close()`
  ihave #Hapkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  iunfold authCloser at HaC
  wp_apply HaC $$ [$Hapkg $Htpa] as %aerr ⟨-, Htpa⟩
  (try wp_auto)
  -- `s.bemu.Lock(); s.be.Close(); s.bemu.Unlock()`: the lock's invariant kept whole (the apply
  -- side's half of `s.be` reads it)
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvBemuReaderAt at Hbr
  wp_apply (lc := 1) sync.RWMutex.wp_Lock $$ [$Hbr] as ⟨Hbl, Hbm⟩
  (try wp_auto)
  -- (2026-12-05, `/version`'s item 1) `bemu`'s open share of `d`, from its lock invariant: open, since the live
  -- flag is still `false`; with it the census gives the backend's whole open token
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hbm with Hbm
  iunfold bemuP at Hbm
  icases Hbm with ⟨%d1, %c1, Hbe1, Hg1, #Hro1, Hcl1, Hop1⟩
  ihave %Hk := dghostVar_agree γbe (bkKey d1) _ (bkKey d) _ $$ Hg1 Hγbe
  have hγ : d1.γB = d.γB := congrArg Prod.fst Hk
  have hbe : d1.be = d.be := congrArg Prod.snd Hk
  cases c1
  rotate_left
  · iexfalso
    simp only [↓reduceIte]
    ihave #Hlv1 := Hop1
    ihave %Hf := dghostVar_agree γlv false (DFrac.own 1) true DFrac.discard $$ Hlv Hlv1
    cases Hf
  -- (readclose) `s.beClosed = true`, under the write side
  (try wp_auto)
  ihave HoB : backend.bOpen d.γB backend.rdOpen $$ [Hop1]
  · iExactEq Hop1; simp only [Bool.false_eq_true, ↓reduceIte]; rw [bemuP_QpMul_one, hγ]
  imod Hopen $$ [Hcl Hrds Hmb HoB] with ⟨Hopen, Hmb⟩
  · iframe Hcl Hrds Hmb HoB
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  rw [hbe]
  wp_apply (hBC d.γB d.P W Pk d.be X Y tg) $$ [$Hopen $HX] as %berr ⟨HY, %D, Hsv, Hres⟩
  · iframe #
  (try wp_auto)
  -- the backend closed: the live flag `true` for good, `bemuP`'s closed case
  imod dghostVar_update true γlv false $$ Hlv with Hlv
  imod dghostVar_persist γlv 1 true $$ Hlv with #Hlv
  wp_apply sync.RWMutex.wp_Unlock $$ [$Hbl Hbe1 Hg1 Hcl1] as Hbr
  · iframe #; inext
    iunfold bemuP
    iexists d1, true
    simp only [↓reduceIte]
    iframe Hg1 Hro1 Hlv Hcl1
    rw [hbe]; iexact Hbe1
  (try wp_auto)
  -- `s.compactor.Stop()`, if any
  iunfold compactorOk at Hcpok
  icases Hcpok with (%Hnil | ⟨%T, %P, #Hcok⟩)
  · subst Hnil
    (try wp_auto)
    iapply HΦ
    iunfold srvBemuReaderAt
    iframe Htpa Hmb Hbr Hbe Hγbe
    isplitl [HY]
    · iexact HY
    iexists D
    iframe Hsv
    icases Hres with (⟨-, Hf⟩ | %Hbad)
    · ileft; iexact Hf
    · iright; ipureintro; exact Hbad
  iunfold v3compactor.compactorOk at Hcok
  icases Hcok with ⟨%ci, %Hci, -, #HStop, -, -⟩
  subst Hci
  (try wp_auto)
  wp_bind (App (Val #(methods ci.ty go!"Stop" ci.v)) (Val #()))
  iapply HStop $$ [] [-]
  · itrivial
  inext
  iintro -
  (try wp_auto)
  iapply HΦ
  iunfold srvBemuReaderAt
  iframe Htpa Hmb Hbr Hbe Hγbe
  isplitl [HY]
  · iexact HY
  iexists D
  iframe Hsv
  icases Hres with (⟨-, Hf⟩ | %Hbad)
  · ileft; iexact Hf
  · iright; ipureintro; exact Hbad

end proof

end EtcdGrove
end Perennial
