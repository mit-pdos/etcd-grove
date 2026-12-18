module boltlongname

go 1.25.0

// Upstream bbolt v1.5.0 (etcd-io/bbolt@e7a8b2dd, the version etcd's go.mod uses). go.fork.mod
// (-modfile=go.fork.mod) runs the same test against the goosed fork at etcd-grove's pin.
require go.etcd.io/bbolt v1.5.0

require golang.org/x/sys v0.45.0 // indirect
