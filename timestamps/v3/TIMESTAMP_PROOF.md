# Cryptographic Timestamp Proof — paper_connectome-gain-stability (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_connectome-gain-stability (v3)`
- **Proof Package Generated:** `2026-12-22 15:33:55 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `25e302334921e7bf6267238e016b2d853cae0ad7963a1917fc11c08c5b3120dd`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:33:49 UTC** (signed by DigiCert, serial `0xDFC3C5CD4AC88E2D402D1766A6BF529A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:33 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `connectome_gain_stability_v3.pdf` | 1,051,408 | `43b1f53aa8bfd4e42b0bb93ad4e8a0087ed1cfc01ae3daf13ea37949a43be640` |
| `connectome_gain_stability_v3.tex` | 108,446 | `bf004ee9b9532824e09ba02344a01cecbe712dfc1c8f4b7c7d807f9ce21651e0` |
| `connectome_gain_stability_v3_source.zip` | 243,186 | `02bd92526877e582b6b3f82ce3c2e8c0576047ca84339d331717b75d8aa5bcb5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `25e302334921e7bf6267238e016b2d853cae0ad7963a1917fc11c08c5b3120dd`) at **`2026-12-22 15:33:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `connectome_gain_stability_v3.pdf.tsr` certifies `connectome_gain_stability_v3.pdf` (SHA-256 `43b1f53aa8bfd4e42b0bb93ad4e8a0087ed1cfc01ae3daf13ea37949a43be640`) at **`2026-12-22 15:33:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `25e302334921e7bf6267238e016b2d853cae0ad7963a1917fc11c08c5b3120dd`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `connectome_gain_stability_v3.pdf.ots` certifies `connectome_gain_stability_v3.pdf` (SHA-256 `43b1f53aa8bfd4e42b0bb93ad4e8a0087ed1cfc01ae3daf13ea37949a43be640`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25531111
- **GitHub:** https://github.com/david44hello/paper_connectome-gain-stability/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25531111`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_connectome-gain-stability/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_connectome-gain-stability`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_connectome-gain-stability (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `connectome_gain_stability_v3.pdf` and `connectome_gain_stability_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
