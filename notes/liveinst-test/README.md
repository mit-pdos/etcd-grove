# The live install's retired backends (#92 finding 10, design `/shared/tmp/ps2/m6/finding10-design-d4.md`)

Evidence for the data store's live-install phase (`robust/DataRep.lean`, `DataPh.live`, the retired pool): Go tests of
`applySnapshot`'s data side at the etcd fork `94728676f`, with the server's shared `BackendHooks`. Both pass. To run:
copy `live_install_retired_test.go` into the fork's `server/storage/` and run
`GOTOOLCHAIN=go1.27.3 go test ./storage/ -run TestLiveInstall -v`.

- `TestLiveInstallRetiredBackendMissesDB` (gaps G1, G4): the old backend commits after the rename, at the old index
  before `SetBackend` and at the new one after it (its closing commit), onto its old contents; those commits land on the
  unlinked inode: `db` holds the image and the new backend's commits only. A hard link kept to the old inode shows the
  old contents at the new index (not an image).
- `TestLiveInstallTwoRetiredOverlap` (gap G3): a reader on the old backend keeps its `Close` blocked while the next
  install retires the next backend: two retired backends coexist; `db` holds the last image.
