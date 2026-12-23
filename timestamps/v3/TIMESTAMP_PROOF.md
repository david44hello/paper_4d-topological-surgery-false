# Cryptographic Timestamp Proof — paper_4d-topological-surgery-false (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_4d-topological-surgery-false (v3)`
- **Proof Package Generated:** `2026-12-23 05:49:03 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `54bf67e25a471f54cd3bcdaeda5087279672fa0578c4fbafce7713e6cf1f011a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:49:01 UTC** (signed by DigiCert, serial `0x349DBC294849CD293528FB6DC4A277A5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `4d_topological_surgery_false_v3.pdf` | 713,201 | `03bffb6adbf3efce7b4c5fe9c0523b1901d08daf37e3167116c24ec0b9245a42` |
| `4d_topological_surgery_false_v3.tex` | 128,118 | `0bd479ec172b4a3bf5524ef368137526ed5240f4e0ff3b5fc5b2a137bb785d17` |
| `4d_topological_surgery_false_v3_source.zip` | 38,078 | `dc272e2fbc0a55cd58797a3ca5053e86a25f83e55bac97bdd573553189eb7a84` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `54bf67e25a471f54cd3bcdaeda5087279672fa0578c4fbafce7713e6cf1f011a`) at **`2026-12-23 05:49:01 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `4d_topological_surgery_false_v3.pdf.tsr` certifies `4d_topological_surgery_false_v3.pdf` (SHA-256 `03bffb6adbf3efce7b4c5fe9c0523b1901d08daf37e3167116c24ec0b9245a42`) at **`2026-12-23 05:49:01 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `54bf67e25a471f54cd3bcdaeda5087279672fa0578c4fbafce7713e6cf1f011a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `4d_topological_surgery_false_v3.pdf.ots` certifies `4d_topological_surgery_false_v3.pdf` (SHA-256 `03bffb6adbf3efce7b4c5fe9c0523b1901d08daf37e3167116c24ec0b9245a42`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25553530
- **GitHub:** https://github.com/david44hello/paper_4d-topological-surgery-false/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25553530`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_4d-topological-surgery-false/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_4d-topological-surgery-false`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_4d-topological-surgery-false (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `4d_topological_surgery_false_v3.pdf` and `4d_topological_surgery_false_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
