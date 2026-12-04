module boltreader

go 1.25.0

// The goosed fork at etcd-grove's pin (etc/goose.py, project bbolt). To test another checkout (upstream
// main, or a copy with gofail's failpoints enabled), point this replace at it, or use -modfile.
replace go.etcd.io/bbolt => github.com/upamanyus/bbolt v0.0.0-20261128230845-c7bf5a986915

require go.etcd.io/bbolt v0.0.0-00010101000000-000000000000

require golang.org/x/sys v0.45.0 // indirect
