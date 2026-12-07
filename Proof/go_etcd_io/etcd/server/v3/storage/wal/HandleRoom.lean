/- Lean-first (no Rocq counterpart).

# The fresh tail's headers end below `2 ^ 43` (unit `noioerr`, `notes/wal-units/noioerr.md`)

`cutHdrs_room` (a cut's headers) and `createStream_room` (`Create`'s): the bounds `cut.spec`'s post and
`Create`'s proof state on the fresh segment. Until 2026-12-06 this file also held the handle with room before
`maxBytes`, `walOpenWFR … walFreshRoom`, which `walHdl`'s covered arm carried; `NoFileMax`'s step guarantee
replaced it (`notes/wal-hdl-room.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HandleLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.StreamBound
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateHdr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section pure
variable [GooseExts]

/-- A cut's headers end below `2 ^ 43`. -/
theorem cutHdrs_room (Mr : WalMarshal) (md : List w8) (hs : HardStateM) (c : w32)
    (hsz : md.length + (Mr.encState hs).length < 2 ^ 42) :
    (recFrames walCodec (chainRecs walCodec c (cutHdrDs Mr md hs))).length ≤ 2 ^ 43 := by
  rw [cutHdrRecs_frames]
  have h1 := frame_walRecEnc_tight crcType (hash.crc32.crc32c c []) [] (by decide) (by simp)
  have h2 := frame_walRecEnc_tight metadataType (hash.crc32.crc32c (hash.crc32.crc32c c []) md) md
    (by decide) (by omega)
  have h3 := frame_walRecEnc_tight stateType (hash.crc32.crc32c (hash.crc32.crc32c
    (hash.crc32.crc32c c []) md) (Mr.encState hs)) (Mr.encState hs) (by decide) (by omega)
  simp only [List.length_nil] at h1
  split <;> simp only [List.length_append, List.length_nil] <;> omega

/-- `Create`'s headers end below `2 ^ 43`. -/
theorem createStream_room (Mr : WalMarshal) (md : List w8) (hMr : WalMarshalCreateOk Mr)
    (hmd : md.length < 2 ^ 41) : (createStream Mr md).length ≤ 2 ^ 43 := by
  rw [createStream_frames Mr md hMr]
  unfold snapFrame
  have h1 := frame_walRecEnc_tight crcType (hash.crc32.crc32c 0#32 []) [] (by decide) (by simp)
  have h2 := frame_walRecEnc_tight metadataType (hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) md) md
    (by decide) (by omega)
  have h3 := frame_walRecEnc_tight snapshotType (hash.crc32.crc32c (hash.crc32.crc32c
    (hash.crc32.crc32c 0#32 []) md) (Mr.encSnap snapC0.model true)) (Mr.encSnap snapC0.model true) (by decide)
    (by
      have h4 : (Mr.encSnap snapC0.model true).length < 2 ^ 8 := by
        rw [hMr.2, hMr.1]; simp [snapC0, snapEnc, optVarintField, optBytesField, varintEnc]
      omega)
  have h4 : (Mr.encSnap snapC0.model true).length < 2 ^ 8 := by
    rw [hMr.2, hMr.1]; simp [snapC0, snapEnc, optVarintField, optBytesField, varintEnc]
  simp only [List.length_nil, List.length_append] at h1 ⊢
  omega

end pure

end WalFs
end EtcdGrove
end Perennial

end
