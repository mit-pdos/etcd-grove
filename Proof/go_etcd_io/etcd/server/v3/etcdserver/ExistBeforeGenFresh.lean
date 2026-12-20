/-
**`existBefore.dir.law`'s case `(gen, fresh)`** (#99 boot8, 2026-12-19; the lead's ruling: proved, not a hypothesis of
theorems A/C). Lean-first. A defs module: the theorem takes `wal.Exist.spec` (at the WAL area's instances) as `hE`, as
`ExistBeforeProofs.lean`'s cases do; `ExistBeforeGenFreshLinked.lean` passes the WAL Link's `walfs.wal.wp_Exist`.

`bootFirstK_step5`'s argument, once per arm of the fresh data directory's WAL area (`walAreaFreshAK`,
`walAreaBlankAK`, `walAreaUnnamedAK`): the WAL directory's state read from the keep slot (`bootFirstK_existAU`, at
code's half of the row's state ghost `γw`), the call's resources from the area (the area's call permission, whole in
the fresh arm; in the blank and unnamed arms its half on the area's root and `walFilesRK`'s half on the WAL directory,
the same key, `walArea_callKey_dir`), the slot's generation the caller's (`SrvCustody.atHeap`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeProofs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.E.BootFirstKRm

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A witness of the first start's key** (#99 boot9): some `SrvKN` satisfies `srvKeyF …` at every phase (its
fields the key's names, the rest arbitrary), the `kp` that `bootFirstK_step5` (`hkp : ∀ ph, kr ph kp`) takes. -/
theorem srvKeyF_witness (ρ : ReqNames) (γ : SrvRaft) (γc γi γo γoq : GName) (a : WalA GF) (sd : w64 → IProp GF)
    (x : CrashNames) (γw γk γd γdr : GName) :
    ∃ kp : SrvKN GF, kp.h.toWalA = a ∧ kp.γw = γw ∧ ∀ ph, srvKeyF ρ γ γc γi γo γoq a sd x γw γk γd γdr ph kp :=
  let sh : WalFs.WalShN := { γ := γc, γl := γc, inc := 0, mu := default }
  let h : WalH GF := { toWalA := a, inj := inferInstance, w := null, γ := sh, md := [], γh := γc }
  ⟨{ γ := γ, ρo := ρ, h := h,
     νk := { ν := { h := h, view := γc, cm := γc, ok := γc, stop := γc, app := γc }, tk := γc, x := x, tkn := γc,
             sd := sd, γu := γc, γc := γc, γs := γc, ab := fun _ _ => iprop(True), bc := iprop(True), rk := 0 },
     cid := W64 0, γb := default, i0 := default, Dl := ∅, Dn := ∅, J := default, γd := γd, γm := γc, jd := default,
     γc := γc, γi := γi, γo := γo, γq := γc, γpf := γc, γw := γw, γk := γk, γdr := γdr, γoq := γoq },
   rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **`existBefore.dir.law`'s case `(gen, fresh ctxs)`** (see the file header). -/
theorem existBefore.dir_gen_fresh_of
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (κ : SrvCustody GF) (hκ : κ.keeps = true) (ctxs : List (List w8)) (γ : SrvRaft) (ρ : ReqNames)
    (id : w64) (dd : GoString) (hat : κ.atHeap (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        srvMemberDir κ γ ρ id dd (.fresh ctxs) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(srvWalDirOf dd)))
    {{ (b : Bool), RET #b; srvMemberDir κ γ ρ id dd (.fresh ctxs) }} := by
  -- (#99 boot10) the custody is a variable of the statement, not its generation `L`: a bound `L : GooseLocalGS GF` is a
  -- local instance, which the triple's WP would take for the caller's local state (it is `hG`'s, `existBefore.dir.law`)
  cases κ with
  | solo => simp [SrvCustody.keeps] at hκ
  | gen X L γph γt kr KbL KbcL =>
    letI := X.ext; letI := X.semOk; letI := X.has
    iintro %Φ ⟨#Hpkg, Hmd⟩ HΦ
    simp only [srvMemberDir]
    icases Hmd with ⟨%γd, %γc, %γi, %γo, %γoq, %a, %sd, %x, %γw, %γk, %γdr, %Hkr, Hγc, Hγi, Hγk, Hto, Htoq,
      ⟨%i, %o, Hw⟩, Hdr, Har, Hvac, #Hinv, Hph, Hnb, Hreg⟩
    obtain ⟨hkr, hsl⟩ := Hkr
    -- the key's witness (`srvKeyF`'s names, the rest arbitrary), at the row's WAL area and state ghost
    obtain ⟨kp, hka, hkw, hkp⟩ := srvKeyF_witness (GF := GF) ρ γ γc γi γo γoq a sd x γw γk γd γdr
    have hkp' : ∀ ph, kr ph kp := by rw [hkr]; exact hkp
    -- the slot at the caller's generation (`atHeap`)
    have hat' : hG.goose_localGS = { L with goose_go_local_context := hG.goose_localGS.goose_go_local_context } := hat
    ihave #Hinv' : srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init (KbL L)
        (KbcL L) kr γph γt hG.goose_localGS $$ []
    · have e : ∀ M : GooseLocalGS GF, M = { L with goose_go_local_context := hG.goose_localGS.goose_go_local_context } →
          srvKeepInv (GF := GF) (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init
            (KbL L) (KbcL L) kr γph γt M =
          srvKeepInv (GF := GF) (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init
            (KbL L) (KbcL L) kr γph γt L := by
        intro M hM; subst hM; rfl
      rw [e _ hat']
      iexact Hinv
    ihave Hw : ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o) $$ [Hw]
    · rw [hkw]; iexact Hw
    icases Har with (⟨Hf, Hdl⟩ | ⟨Hb, Hdl⟩ | ⟨Hu, Hdl⟩)
    · -- a fresh area: its own call permission and unlocked token
      iunfold walAreaFreshAK at Hf
      icases Hf with ⟨%hp, #Hok, Hdd, Hpath, Hres, Hperm, Htok⟩
      obtain ⟨hdir, hin, hcl, hpth⟩ := hp
      rw [← hdir]
      iapply (bootFirstK_step5 hE γ id dd γd (KbL L) (KbcL L) kr γph γt kp hkp' a hka hin hpth 1 i o)
          $$ [Hpath Hres Hperm Htok Hph Hw]
      · iframe Hpkg Hinv' Hph Hw
        iframe Hok Hpath Hres Hperm Htok
      inext
      iintro %b ⟨⟨Hpath, Hres, Hperm, Htok⟩, Hph, Hw, -⟩
      iapply HΦ
      iexists γd, γc, γi, γo, γoq, a, sd, x, γw, γk, γdr
      isplitr
      · ipureintro; exact ⟨hkr, hsl⟩
      iframe Hγc Hγi Hγk Hto Htoq Hdr Hvac Hinv Hph Hnb Hreg
      isplitl [Hw]
      · iexists i, o; rw [← hkw]; iexact Hw
      ileft
      iframe Hdl
      iunfold walAreaFreshAK
      iframe Hok Hdd Hpath Hres Hperm Htok
      ipureintro; exact ⟨rfl, hin, hcl, hpth⟩
    · -- a blank WAL's area: the root's half of the call permission, `walFilesRK`'s on the WAL directory
      iunfold walAreaBlankAK at Hb
      icases Hb with ⟨%hp, ⟨#Hok, Hdd, Hpath, Hres, Hperm⟩, %wid, %wcid, Hfr⟩
      iunfold walFilesRK at Hfr
      icases Hfr with ⟨%wi, %wd, #Hn, Htok, Hcp2, %hwf, #Hcl⟩
      obtain ⟨hdir, hin, hcl, hpth⟩ := hp
      -- the halves of the call permission, on the area's root and on the WAL directory, are one key's
      icases (letI := a.ext; letI := a.semOk; letI := a.has
          Fs.osPathS_callKey (L := hG.goose_localGS) a.R a.r _ a.jr) $$ Hpath with ⟨Hpath, %hkc⟩
      have hkd := walArea_callKey_dir a hin hkc
      ihave Hcp2 := (letI := a.ext; letI := a.semOk; letI := a.has
          Fs.osCallPerm_congr (L := hG.goose_localGS) _ hkd) $$ Hcp2
      ihave Hperm := (letI := a.ext; letI := a.semOk; letI := a.has
          (Fs.osCallPerm_halves (L := hG.goose_localGS) (Fs.callKey a.R a.r) 1).2) $$ [Hperm Hcp2]
      · iframe
      rw [← hdir]
      iapply (bootFirstK_step5 hE γ id dd γd (KbL L) (KbcL L) kr γph γt kp hkp' a hka hin hpth 1 i o)
          $$ [Hpath Hres Hperm Htok Hph Hw]
      · iframe Hpkg Hinv' Hph Hw
        iframe Hok Hpath Hres Hperm Htok
      inext
      iintro %b ⟨⟨Hpath, Hres, Hperm, Htok⟩, Hph, Hw, -⟩
      icases (letI := a.ext; letI := a.semOk; letI := a.has
          (Fs.osCallPerm_halves (L := hG.goose_localGS) (Fs.callKey a.R a.r) 1).1) $$ Hperm with ⟨Hperm, Hcp2⟩
      ihave Hcp2 := (letI := a.ext; letI := a.semOk; letI := a.has
          Fs.osCallPerm_congr (L := hG.goose_localGS) _ hkd.symm) $$ Hcp2
      iapply HΦ
      iexists γd, γc, γi, γo, γoq, a, sd, x, γw, γk, γdr
      isplitr
      · ipureintro; exact ⟨hkr, hsl⟩
      iframe Hγc Hγi Hγk Hto Htoq Hdr Hvac Hinv Hph Hnb Hreg
      isplitl [Hw]
      · iexists i, o; rw [← hkw]; iexact Hw
      iright; ileft
      iframe Hdl
      iunfold walAreaBlankAK
      isplitr
      · ipureintro; exact ⟨rfl, hin, hcl, hpth⟩
      iframe Hok Hdd Hpath Hres Hperm
      iexists wid, wcid
      iunfold walFilesRK
      iexists wi, wd
      iframe Hn Htok Hcp2 Hcl
      ipureintro; exact hwf
    · -- a blank WAL's area whose name may not be durable: as the blank one's
      iunfold walAreaUnnamedAK at Hu
      icases Hu with ⟨%hp, ⟨#Hok, Hdd, Hpath, Hres, Hperm⟩, %wid, %wcid, %wi, %wd, Htok, Hcp2, %hwf, #Hcl⟩
      obtain ⟨hdir, hin, hcl, hpth⟩ := hp
      -- the halves of the call permission, on the area's root and on the WAL directory, are one key's
      icases (letI := a.ext; letI := a.semOk; letI := a.has
          Fs.osPathS_callKey (L := hG.goose_localGS) a.R a.r _ a.jr) $$ Hpath with ⟨Hpath, %hkc⟩
      have hkd := walArea_callKey_dir a hin hkc
      ihave Hcp2 := (letI := a.ext; letI := a.semOk; letI := a.has
          Fs.osCallPerm_congr (L := hG.goose_localGS) _ hkd) $$ Hcp2
      ihave Hperm := (letI := a.ext; letI := a.semOk; letI := a.has
          (Fs.osCallPerm_halves (L := hG.goose_localGS) (Fs.callKey a.R a.r) 1).2) $$ [Hperm Hcp2]
      · iframe
      rw [← hdir]
      iapply (bootFirstK_step5 hE γ id dd γd (KbL L) (KbcL L) kr γph γt kp hkp' a hka hin hpth 1 i o)
          $$ [Hpath Hres Hperm Htok Hph Hw]
      · iframe Hpkg Hinv' Hph Hw
        iframe Hok Hpath Hres Hperm Htok
      inext
      iintro %b ⟨⟨Hpath, Hres, Hperm, Htok⟩, Hph, Hw, -⟩
      icases (letI := a.ext; letI := a.semOk; letI := a.has
          (Fs.osCallPerm_halves (L := hG.goose_localGS) (Fs.callKey a.R a.r) 1).1) $$ Hperm with ⟨Hperm, Hcp2⟩
      ihave Hcp2 := (letI := a.ext; letI := a.semOk; letI := a.has
          Fs.osCallPerm_congr (L := hG.goose_localGS) _ hkd.symm) $$ Hcp2
      iapply HΦ
      iexists γd, γc, γi, γo, γoq, a, sd, x, γw, γk, γdr
      isplitr
      · ipureintro; exact ⟨hkr, hsl⟩
      iframe Hγc Hγi Hγk Hto Htoq Hdr Hvac Hinv Hph Hnb Hreg
      isplitl [Hw]
      · iexists i, o; rw [← hkw]; iexact Hw
      iright; iright
      iframe Hdl
      iunfold walAreaUnnamedAK
      isplitr
      · ipureintro; exact ⟨rfl, hin, hcl, hpth⟩
      iframe Hok Hdd Hpath Hres Hperm
      iexists wid, wcid, wi, wd
      iframe Htok Hcp2 Hcl
      ipureintro; exact hwf

end proofs

end EtcdGrove
end Perennial

end
