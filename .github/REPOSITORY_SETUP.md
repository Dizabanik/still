# CI and releases

The [CI workflow](workflows/tests.yml) runs on pushes to `main`, on pull
requests and on manual runs. Its `CI required` job depends on the reusable
[build workflow](workflows/build.yml), including the workflow lint and
both platform jobs. Use `CI required` as the status check in the `main`
branch ruleset.

The platform jobs build the release and debug compilers, run CTest and
validate the benchmark outputs. The logs and reports are uploaded for
14 days. The checks run with the default read-only repository token.
The release publication job has write permission to create and publish
the GitHub release.

## Publish a version

1. Update `VERSION` in a reviewed commit. Use a numeric version such as
   `0.1.0` or a prerelease such as `0.1.0-rc.1`.
2. Merge it to `main` and wait for `CI required`.
3. Tag that commit and push the tag.

```sh
git tag -a "v$(cat VERSION)" -m "Whisky $(cat VERSION)"
git push origin "v$(cat VERSION)"
```

The [release workflow](workflows/release.yml) checks that the tag is on
`main` and matches `VERSION`. Release builds use `STILL_NATIVE_CPU=OFF`.
They verify the builds and run a smoke check against each unpacked binary
archive. The source archive includes the pinned timbr sources.

Publication waits for the Linux and macOS binaries and the source archive,
then checks the SHA-256 sidecars. It uploads assets to a draft before
publishing. A retry can complete that draft. A published release cannot
be replaced by this workflow. You can also start a manual run for an
existing version tag.

## Package locally

Run from a clean committed checkout with submodules initialized.

```sh
cmake -S . -B build-release -G Ninja -DCMAKE_BUILD_TYPE=Release -DSTILL_NATIVE_CPU=OFF
cmake --build build-release --parallel
ctest --test-dir build-release --output-on-failure --parallel 2
python3 scripts/package_release.py --build-dir build-release --output dist --source --binary
```

The packager normalizes archive timestamps and ownership. The build
manifest records the source revisions and toolchain used for the binaries.
