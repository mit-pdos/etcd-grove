module boltlongname

go 1.25.0

require go.etcd.io/bbolt v1.5.0

require golang.org/x/sys v0.45.0 // indirect

// The goosed fork at etcd-grove's pin (etc/goose.py, project bbolt: upamanyus/bbolt 8ca0aa7c).
replace go.etcd.io/bbolt => github.com/upamanyus/bbolt v0.0.0-20261205174812-8ca0aa7c0435
