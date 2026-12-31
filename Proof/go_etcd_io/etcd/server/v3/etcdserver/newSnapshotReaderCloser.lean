/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/newSnapshotReaderCloser.lean`. Lean-first (no
Rocq counterpart); D22 S-h, 2026-10-20.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newSnapshotReaderCloser
public import Proof.io.PipeEnds
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.snapshot__WriteTo
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.snapshot__Close
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.github_com.dustin.go_humanize.Bytes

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

/-- A log line's field slice (`wp_slice_literal`). -/
local macro "zap_fields" : tactic => `(tactic| (
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fsl ⟨-, -⟩
  (try wp_auto)))

theorem newSnapshotReaderCloser.wp_proof
    (hPipe : io.PipeExact.wp_pipe_exact.law (GF := GF))
    (hWT : backend.snapshot.WriteTo.specExact (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hCl : backend.snapshot.Close.spec (GF := GF) (hG := hG)) :
    newSnapshotReaderCloser.spec (GF := GF) (hG := hG) := by
  intro lg sp D γ T size hsize
  wp_start as ⟨#Hlg, Hm⟩
  ihave #Pbe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Phum : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
  · iPkgInit
  wp_auto
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  -- the reader's and the writer's errors are `http.errStrOk`: `io.EOF`'s and `io.ErrClosedPipe`'s values
  -- (`errors.New` errors) and `WriteTo`'s error, which the goroutine closes the writer with
  ihave #Hdef := io.PipeExact.defaults_errStrOk $$ Pio
  let R := backend.snapOpenLe (GF := GF) sp D γ (1 : Qp).half T
  wp_apply hPipe R size (fun bs => backend.boltImage bs D ∧ backend.boltImageLe bs T)
      http.errStrOk http.errStrOk hsize $$ [$Pio $Hdef]
    as %pr %pw ⟨%π, He⟩
  iunfold io.PipeExact.ends at He
  icases He with ⟨#Hwok, Hw0, #Hwc, #Hstream, Hdep⟩
  (try wp_auto)
  -- (2026-11-06, `notes/begin-tok-plan.md`) the fork's fresh token comes back to the caller; the
  -- goroutine exits with the one `snapshot.Close` gives back
  wp_apply wp_fork_tok_self $$ [Hm Hw0 snapshot lg pw] as Htok
  · -- the goroutine: `snapshot.WriteTo(pw)`, the log line, `pw.CloseWithError(err)`, then
    -- `snapshot.Close()` (nil: no panic) with the reader's half, which `WriteTo`'s return gives
    wp_auto
    wp_apply hWT sp D γ (1 : Qp).half T size _ (io.PipeExact.writer π R) (io.PipeExact.broken π R)
      (io.writerPlain_pipeWriter #pw) $$ [$Pbe $Hm $Hwok $Hw0] as %n %err ⟨Hs, Hret⟩
    ihave Hpost : iprop(http.errStrOk err ∗ ((∃ bs, io.PipeExact.writer π R true bs) ∨
        (∃ bs xs, io.PipeExact.broken π R bs xs))) $$ [Hret]
    · icases Hret with (⟨%bs, Hw, %h⟩ | ⟨-, #He, Hshort⟩)
      · rw [h.1]
        isplitr
        · iapply http.errStrOk_nil
        ileft; iexists bs; iexact Hw
      iframe He
      icases Hshort with (⟨%bs, Hw, -⟩ | ⟨%bs, %xs, Hb, -⟩)
      · ileft; iexists bs; iexact Hw
      iright; iexists bs, xs; iexact Hb
    icases Hpost with ⟨#HE, Hret⟩
    icases io.PipeExact.returned π R $$ Hret with ⟨Hhalf, #Hi, -, -⟩
    ihave ⟨-, #Hcwe⟩ := Hwc $$ Hi
    iunfold io.PipeExact.closeWith at Hcwe
    ihave #Hre := io.PipeExact.readErr_errStrOk err $$ HE
    ihave Hsn := backend.snapOpenLe_snapOpenQ sp D γ _ T $$ Hs
    ihave Hhalf := backend.snapOpenLe_snapOpenQ sp D γ _ T $$ Hhalf
    ihave Hfull := (backend.snapOpenQ_half sp D γ 1).2 $$ [$Hsn $Hhalf]
    (try wp_auto)
    rcases err with ei | _
    · -- `WriteTo` failed: the warning, the pipe closed with the error
      (try wp_auto)
      wp_apply hHB as %_ -
      wp_apply hStr as %_ -
      wp_apply hErr as %_ -
      (try wp_auto)
      zap_fields
      wp_apply hWarn _ _ _ $$ []
      · iframe #
      (try wp_auto)
      wp_apply Hcwe $$ %(GoInterface.ok ei) [$Hre]
      (try wp_auto)
      wp_apply hCl sp D γ $$ [Hfull] as Htok
      · iframe #; iframe Hfull
      (try wp_auto)
      iframe Htok
      ipureintro; exact isPanic_intoVal ()
    · -- `WriteTo` succeeded: the pipe closed with nil
      (try wp_auto)
      wp_apply hI64 as %_ -
      wp_apply hHB as %_ -
      wp_apply hStr as %_ -
      (try wp_auto)
      zap_fields
      wp_apply hInfo _ _ _ $$ []
      · iframe #
      (try wp_auto)
      wp_apply Hcwe $$ %GoInterface.nil [$Hre]
      (try wp_auto)
      wp_apply hCl sp D γ $$ [Hfull] as Htok
      · iframe #; iframe Hfull
      (try wp_auto)
      iframe Htok
      ipureintro; exact isPanic_intoVal ()
  · (try wp_auto)
    iapply HΦ
    iframe Htok
    iintro Hh
    imod Hdep $$ Hh with ⟨Hr0, #Hcl, -⟩
    imodintro
    iframe Hcl
    unfold io.exactReader
    iexists _, (io.PipeExact.reader π R size
      (fun bs => backend.boltImage bs D ∧ backend.boltImageLe bs T))
    iframe Hstream Hr0
    isplitr
    · ipureintro; rfl
    iintro !> %r Hr
    iapply io.PipeExact.reader_bound $$ Hr

end proof

end EtcdGrove
end Perennial
